"""
Kook Forecast: data fetcher, run by GitHub Actions every hour.

Reads (only things Bob types by hand live in Google Sheets):
  - Sessions tab (published CSV, env KOOK_SESSIONS_CSV)  copied into the log as-is

Fetches:
  - Open-Meteo wind models, wave models and modelled tide, per spot
  - Live wind: AEMET stations (env AEMET_API_KEY) and the Canary Islands Government's, by GRAFCAN (env GRAFCAN_API_KEY)
  - Puertos del Estado Canary Islands wave model, Fuerteventura tide gauge
  - Wave buoys of the Canary Islands (Puertos del Estado, Portus)
  - AEMET HARMONIE-AROME 2.5 km (Canarias): wind, gusts, direction, rain, lightning, cloud per spot (in bands)
  - AEMET hourly forecast for La Oliva (exact wind, gusts, sky, rain; shown only for north Fuerteventura)
  - Official tide tables (Instituto Hidrografico de la Marina), a whole year at a time, once a year

Writes into the data folder (published to the kook-data branch by the workflow):
  forecast.json            everything the page shows
  log/observations.csv     every station reading, appended
  log/forecasts.csv        model forecasts at the stations around north Fuerteventura, 3 times a day (for calibration)
  log/wave_forecasts.csv   wave model forecasts at the buoys, 3 times a day (for calibration, against buoys.csv)
  tides/PORT_YYYY.json     one per harbour (ptorosario, morrojable, arrecife...): official highs and lows for the year; tides/coef_YYYY.json   tide coefficients
  log/wave_parts.csv       total sea, both swells and wind sea of every wave model, at the buoys and three spots, 3 times a day
  log/tidegauge.csv        tide gauge readings (10-min means), to find its fixed zero against the official tables
  log/station_check.csv    ECMWF's wind at every station, 3 times a day (to find the sheltered and the useless ones)
  log/sessions.csv         copy of the Sessions tab
  log/buoys.csv            every buoy reading, appended
  log/buoys_raw.csv        the same readings with everything each buoy sends (peak direction, spread, mean period...), as JSON
Each source is independent: if one fails, the rest is still written and the error is listed.
"""
import csv
import datetime as dt
import io
import json
import math
import os
import sys
import tempfile
import urllib.parse

import numpy as np
import requests

DATA = os.environ.get("KOOK_DATA_DIR") or os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "data")
UA = {"User-Agent": "KookForecast (satsfortrash.com)"}
UTC = dt.timezone.utc
try:
    from zoneinfo import ZoneInfo
    CANARY = ZoneInfo("Atlantic/Canary")
except Exception:   # no tz database: winter time is UTC
    CANARY = UTC
THREDDS = "https://opendap.puertos.es/thredds/fileServer"

FORECAST_DAYS = 7
KN_PER_MS = 1.943844

# Open-Meteo ids, checked against Open-Meteo's source code.
# DWD EWAM is left out: its grid starts at 30°N, north of the Canaries.
WIND_MODELS = {
    "ecmwf_ifs": "ECMWF 9 km",          # IFS HRES at full 9 km, open data since Oct 2025
    "ecmwf_ifs025": "ECMWF",
    "ecmwf_aifs025_single": "ECMWF AI",
    "gfs_seamless": "GFS",
    "icon_seamless": "ICON",
    "meteofrance_seamless": "Météo-France",
    "ukmo_seamless": "UK Met",
}
# Best match is left out: here it just repeats MF wave (and would count twice in Combined).
# ECMWF WAM 0.1 returned no data for this area, so the 0.25 version is used.
WAVE_MODELS = {
    "ecmwf_wam": "ECMWF WAM 9 km",      # 9 km wave model; if Open-Meteo has no data here it is just skipped
    "ecmwf_wam025": "ECMWF WAM",
    "meteofrance_wave": "MF wave",
    "ncep_gfswave016": "GFS wave",
}

AEMET_EXTRA_IDS = ["C249I"]                 # Fuerteventura airport, always included
OBS_BOX = (27.50, -18.30, 29.50, -13.30)    # AEMET stations in this box: south, west, north, east (all the Canary Islands)
OBS_MAX_ALT = 200                           # metres: higher ones say little about the coast. A spot's own stations (ZONES, SPOT_LIVE) always count
CAL_BOX = (28.55, -14.20, 29.00, -13.40)    # only here the wind models are logged against the stations (north Fuerteventura; the log would grow too much)
DROPPED_IDS = {"C258K", "C018J", "GCFV", "GCRR"}     # not used (Bob, 23 Dec 2026): La Oliva is inland and sheltered; the airports' METARs repeat AEMET's own stations
LOG_RUN_HOURS_UTC = (8, 14, 20)             # when model forecasts at the stations are saved (models published ~5-7 h after 00/06/12 UTC)
LOG_MAX_LEAD, LOG_STEP = 48, 3

WAVE_HOURS = 72
PUERTOS_MAX_MINUTES = 8     # time budget for the Puertos wave files
TIDE_FILE = "tidegauge_fue2/{Y}/{m}/MIR2Z_Fuerteventura_Fue2_3469_{Y}{m}{d}.nc4"
TIDE_NAME = "Fuerteventura (Puerto del Rosario)"
# This gauge's SLEV goes DOWN when the water goes up (it behaves like the sensor-to-water distance):
# checked on 19-20 Dec 2026 against the official IHM tide table for Corralejo (AEMET beach forecast).
# Highs and lows matched within ~15 min, but swapped. So the sign is flipped.
TIDE_INVERT = True
TIDE_POS = (28.49, -13.86)

# The spots by zone: name, lat, lon, the way it faces (degrees), notes. Kept here since 23 Dec 2026; the Sheet's Spots tab is no longer read.
# "to check" = position estimated from maps, still to be confirmed by Bob.
SPOTS = {
    "fuerte-n": [
        ("Puerto Lajas", 28.54388, -13.83362, 112.5, "Bob's pin, 31 Dec 2026"),
        ("El Burro", 28.68738, -13.83100, 80, "Bob's pin, 31 Dec 2026"),
        ("Entubadera", 28.71569, -13.83919, 60, "Bob's pin, 31 Dec 2026"),
        ("Flag Beach", 28.72374, -13.84208, 90, "Bob's pin, 31 Dec 2026"),
        ("Punta Elena", 28.73216, -13.85879, 30, "Bob's pin, 31 Dec 2026"),
        ("Bunker", 28.72769, -13.84545, 30, "Bob's pin, 31 Dec 2026"),
        ("Lobos", 28.74765, -13.83241, 247.5, "Bob's pin, 31 Dec 2026"),
        ("Muelle", 28.74563, -13.86556, 20, "Bob's pin, 31 Dec 2026"),
        ("Bristol", 28.74679, -13.87370, 45, "Bob's pin, 31 Dec 2026"),
        ("Generoso", 28.75461, -13.88511, 22.5, "Bob's pin, 31 Dec 2026"),
        ("Mejillones", 28.75318, -13.90040, 0, "Bob's pin, 31 Dec 2026"),
        ("Caleta outside", 28.75106, -13.92414, 0, "Bob's pin, 31 Dec 2026"),
        ("Majanicho", 28.74382, -13.93484, 315, "Bob's pin, 31 Dec 2026"),
        ("La Derecha", 28.74077, -13.95085, 345, "The Bubble; Bob's pin, 31 Dec 2026"),
        ("Alemanes", 28.73820, -13.95399, 345, "Bob's pin, 31 Dec 2026"),
        ("El Hierro", 28.73970, -13.95174, 345, "Bob's pin, 31 Dec 2026"),
        ("Punta Blanca", 28.72417, -13.98821, 340, "Bob's pin, 31 Dec 2026"),
        ("Punta Gorda", 28.71909, -13.99941, 315, "Bob's pin, 31 Dec 2026"),
        ("Cotillo playa", 28.66872, -14.01076, 292.5, "Bob's pin, 31 Dec 2026"),
        ("Esquinzo", 28.63446, -14.02683, 292.5, "Bob's pin, 31 Dec 2026"),
    ],
    "fuerte-s": [
        ("La Pared", 28.21389, -14.22383, 315, "Bob's pin, 31 Dec 2026"),
        ("Playa de Sotavento", 28.13165, -14.24468, 112.5, "Bob's pin, 31 Dec 2026"),
        ("Morro Jable", 28.04915, -14.35097, 202.5, "Bob's pin, 31 Dec 2026"),
        ("Salinas", 28.07637, -14.46967, 202.5, "Bob's coordinates"),
        ("La Turbia", 28.07275, -14.50484, 315, "Bob's pin, 31 Dec 2026"),
    ],
    "lanzarote": [
        ("Famara", 29.11537, -13.55738, 337.5, "Bob's pin, 31 Dec 2026"),
        ("La Santa", 29.11195, -13.66204, 315, "Bob's pin, 31 Dec 2026"),
        ("Costa Teguise", 28.99893, -13.48780, 135, "Bob's pin, 31 Dec 2026"),
    ],
    "gran-canaria": [
        ("Las Canteras", 28.14484, -15.43179, 315, "Bob's pin, 31 Dec 2026"),
        ("El Frontón", 28.15910, -15.66847, 0, "Bob's pin, 31 Dec 2026"),
        ("Vargas", 27.88891, -15.39402, 90, "Bob's pin, 31 Dec 2026"),
        ("Pozo Izquierdo", 27.82149, -15.42341, 67.5, "Bob's pin, 31 Dec 2026"),
        ("Playa del Inglés", 27.73837, -15.56969, 135, "Bob's pin, 31 Dec 2026"),
    ],
    "tenerife": [
        ("Punta Hidalgo", 28.5700, -16.3400, 315, "surf guide, within 1 km"),
        ("Puerto de la Cruz", 28.4175, -16.5411, 0, "surf guide"),
        ("El Médano", 28.0407, -16.5427, 135, "surf guide"),
        ("Las Américas", 28.06172, -16.73419, 315, "Bob's pin, 31 Dec 2026"),
    ],
    "la-palma": [
        ("Los Nogales", 28.7620, -17.7330, 67.5, "to check"),
        ("Bujarén", 28.82723, -17.96148, 337.5, "Bob's coordinates"),
        ("La Nueva", 28.6040, -17.9220, 270, "to check"),
    ],
    "la-gomera": [
        ("Hermigua", 28.1800, -17.1830, 0, "to check"),
        ("Valle Gran Rey", 28.0950, -17.3450, 270, "to check"),
    ],
    "el-hierro": [
        ("El Verodal", 27.7510, -18.1550, 270, "to check"),
        ("Timijiraque", 27.7700, -17.9150, 90, "to check"),
    ],
}
# Real data for each spot: stations, AEMET's (C...) and GRAFCAN's (G + their number) (the first one with a recent reading is the main one; if none has, the page takes the nearest),
# the buoy, and the harbour of the official tide tables. By zone, and then what is different for a spot.
# Main buoy: 2442 for every spot (Bob, 29 Dec 2026); perhaps another from June to August, when the NE wind sea rules.
# Buoys: 2442 Gran Canaria (north, open ocean), 1414 Las Palmas Este, 1421 Santa Cruz de Tenerife, 2446 Tenerife Sur.
ZONES = {
    "fuerte-n": {"st": ["C259X"], "buoy": "2442", "port": "ptorosario"},
    "fuerte-s": {"st": ["C229J", "C239N"], "buoy": "2442", "port": "morrojable"},
    "lanzarote": {"st": ["C029O"], "buoy": "2442", "port": "arrecife"},
    "gran-canaria": {"st": ["C649I"], "buoy": "2442", "port": "ptolaluz"},
    "tenerife": {"st": ["C429I"], "buoy": "2442", "port": "stacruztenerife"},
    "la-palma": {"st": ["C139E"], "buoy": "2442", "port": "stacruzpalma"},
    "la-gomera": {"st": ["C329Z"], "buoy": "2442", "port": "sansebastiangomera"},
    "el-hierro": {"st": ["C929I"], "buoy": "2442", "port": "ptolaestaca"},
}
SPOT_LIVE = {
    "Puerto Lajas": {"st": ["C249I", "C259X"]},
    **{n: {"st": ["G48", "C259X"]} for n in ("Punta Blanca", "Punta Gorda", "Cotillo playa", "Esquinzo")},     # El Cotillo, a good one (Bob, 29 Dec 2026)
    "La Pared": {"st": ["G58", "C239N", "C229J"]},
    "Playa de Sotavento": {"st": ["G58", "C229J", "C239N"]},
    "Famara": {"st": ["G6", "C839X", "C029O"]},
    "La Santa": {"st": ["C839X", "C029O"]},          # La Graciosa's heliport: same side, open to the north
    "Costa Teguise": {"st": ["G11", "C029R", "C029O"]},
    "Las Canteras": {"st": ["C669B", "C659M"]},
    "El Frontón": {"st": ["C619X", "C669B"], "port": "ptolasnieves"},
    "Vargas": {"port": "arinaga"},
    "Pozo Izquierdo": {"st": ["C639U", "C649I"], "port": "arinaga"},
    "Playa del Inglés": {"st": ["C689E"], "port": "pasitoblanco"},
    "Punta Hidalgo": {"st": ["G49", "C449C"]},
    "Puerto de la Cruz": {"st": ["C459Z", "C469E"],     # C459Z was silent on 29 Dec 2026; Garachico is on the same coast
                          "port": "ptocruz"},
    "El Médano": {"port": "granadilla"},
    "Las Américas": {"st": ["G47", "C429I"], "port": "loscristianos"},
    "Los Nogales": {"st": ["G57", "C139E"]},
    "La Nueva": {"st": ["C129Z", "C139E"]},
    "Bujarén": {"st": ["C129Z", "C139E"]},
    "Hermigua": {"st": ["G40", "C328W", "C329Z"]},
    "Valle Gran Rey": {"st": ["C319W", "C329Z"]},
    "El Verodal": {"st": ["C939T", "C929I"]},
}
SPOT_STATIONS = {i for z in list(ZONES.values()) + list(SPOT_LIVE.values()) for i in z.get("st", [])}
SEA_SIDE = {"Lobos": 315}   # where the open water is, when it isn't straight ahead: 4 km WSW of Lobos is Corralejo

OBS_COLS = ["time_utc", "source", "station_id", "station", "lat", "lon", "wind_kn", "gust_kn", "dir"]
FC_COLS = ["run_utc", "model", "source", "station_id", "valid_utc", "lead_h", "wind_kn", "gust_kn", "dir"]
WFC_COLS = ["run_utc", "model", "station_id", "valid_utc", "lead_h", "hs_m", "period_s", "peak_period_s", "dir"]

errors = []
wave_log = []    # what went wrong in the last wave forecast log; kept in forecast.json, not shown on the page


def log(*a):
    print(*a, file=sys.stderr, flush=True)


def num(v):
    try:
        return float(str(v).strip().replace(",", "."))
    except ValueError:
        return float("nan")


def iso(ts):
    return dt.datetime.fromtimestamp(ts, UTC).strftime("%Y-%m-%dT%H:%MZ")


def from_iso(s):
    return dt.datetime.strptime(s, "%Y-%m-%dT%H:%MZ").replace(tzinfo=UTC).timestamp()


def r0(x):
    return None if x is None or not np.isfinite(x) else int(round(float(x)))


def r(x, n=1):
    return None if x is None or not np.isfinite(x) else round(float(x), n)


# ---------------------------------------------------------------- Google Sheet (hand-filled)

def sheet_csv(url):
    resp = requests.get(url, headers=UA, timeout=60)
    resp.raise_for_status()
    resp.encoding = "utf-8"
    text = resp.text
    if text.lstrip().startswith("<"):
        raise RuntimeError("the link returned a web page, not CSV: publish the tab as CSV")
    return list(csv.reader(io.StringIO(text)))


def load_spots():
    out = []
    for zone, rows in SPOTS.items():
        for n, la, lo, d, no in rows:
            sp = dict({"name": n, "lat": la, "lon": lo, "facing": float(d), "notes": no, "zone": zone}, **ZONES[zone])
            sp.update(SPOT_LIVE.get(n, {}))
            if n in SEA_SIDE:
                sp["sea"] = SEA_SIDE[n]
            out.append(sp)
    return out


def copy_sessions():
    url = os.environ.get("KOOK_SESSIONS_CSV", "").strip()
    if not url:
        return
    rows = sheet_csv(url)
    os.makedirs(os.path.join(DATA, "log"), exist_ok=True)
    with open(os.path.join(DATA, "log", "sessions.csv"), "w", newline="", encoding="utf-8") as f:
        csv.writer(f).writerows(rows)
    log("sessions copied:", max(0, len(rows) - 1))


def sea_point(s):
    """~4 km out to sea along the spot's facing: wave models need open water."""
    f = s.get("sea", s.get("facing"))
    if f is None:
        return s["lat"], s["lon"]
    a = math.radians(f)
    d = 0.035
    return s["lat"] + d * math.cos(a), s["lon"] + d * math.sin(a) / math.cos(math.radians(s["lat"]))


# ---------------------------------------------------------------- AEMET HARMONIE-AROME 2.5 km
# AEMET publishes it as coloured GeoTIFF maps (one per field and hour, 48 h, in a .tar.gz), not as numbers:
# each colour is a band of values, listed in the file's own metadata. We read the band at each spot.
HARMONIE_URL = "https://www.aemet.es/es/api-eltiempo/modelos/download/harmonie/CAN"
HARMONIE_FIELDS = {"32": "w", "228": "g", "61_1HH": "r", "207": "l", "71": "c", "11": "t"}   # wind km/h, gust km/h, rain mm/1h, lightning, cloud %, temperature C
HARMONIE_EVERY_H = 3   # download at most every 3 hours (about 7 MB)


def near_shore(s):
    """Halfway between the spot and the 4 km sea point (about 2 km out): local, but over water."""
    la, lo = sea_point(s)
    return (s["lat"] + la) / 2, (s["lon"] + lo) / 2


def _tif_bands(content):
    """Decode one coloured map: returns (pixels, palette [(low, high, rgb)], lon0, lat0, step)."""
    import ast
    import re
    from PIL import Image
    im = Image.open(io.BytesIO(content))
    scale, tie = im.tag_v2.get(33550), im.tag_v2.get(33922)
    md = str(im.tag_v2.get(42112) or "")
    esc = re.search(r'ESCALA">(.*?)</Item', md, re.S)
    if not (scale and tie and esc):
        raise RuntimeError("HARMONIE map without georeference or colour scale")
    scale_d = ast.literal_eval(esc.group(1).replace("&apos;", "'").replace("&quot;", '"'))
    pal = []
    for e in scale_d["Lista RGBA"]:
        lo, hi = e["Valores"]
        pal.append((float(lo), None if hi in ("", None) else float(hi), np.array([int(x) for x in e["RGBA"][:3]])))
    px = np.asarray(im.convert("RGBA"), dtype=int)   # transparent pixel = nothing (no rain, no lightning, clear sky)
    return px, pal, tie[3], tie[4], scale[0], scale[1]


def _band_at(dec, lat, lon):
    """Band at a point. The spot's own pixel wins when its colour is clearly one of the legend's
    (keeps 1-pixel lulls and accelerations, e.g. behind Lobos). Only a 'dirty' pixel (JPEG noise,
    about 5% of them) is decided by the majority of the 3x3 around it."""
    px, pal, lon0, lat0, dx, dy = dec
    c, r = int((lon - lon0) / dx), int((lat0 - lat) / dy)
    if not (0 <= r < px.shape[0] and 0 <= c < px.shape[1]):
        return None
    if px[r, c, 3] < 128:
        return [0, 0]
    d0 = [int(((p[2] - px[r, c, :3]) ** 2).sum()) for p in pal]
    k0 = int(np.argmin(d0))
    if d0[k0] <= 20 ** 2:
        return [pal[k0][0], pal[k0][1]]
    votes = {}
    for rr in range(max(0, r - 1), min(px.shape[0], r + 2)):
        for cc in range(max(0, c - 1), min(px.shape[1], c + 2)):
            w = 3 if (rr, cc) == (r, c) else 1
            if px[rr, cc, 3] < 128:
                votes[-1] = votes.get(-1, 0) + w
                continue
            d = [int(((p[2] - px[rr, cc, :3]) ** 2).sum()) for p in pal]
            k = int(np.argmin(d))
            if d[k] < 60 ** 2:      # far from every colour: background, not data
                votes[k] = votes.get(k, 0) + w
    if not votes:
        return None
    k = max(votes, key=votes.get)
    if k == -1:
        return [0, 0]
    lo, hi, _ = pal[k]
    return [lo, hi]


def _temp_at(dec, lat, lon):
    """The temperature maps can be blank over water: take the nearest coloured pixel within ~7 km."""
    px, pal, lon0, lat0, dx, dy = dec
    c, r = int((lon - lon0) / dx), int((lat0 - lat) / dy)
    best = None
    for rr in range(max(0, r - 3), min(px.shape[0], r + 4)):
        for cc in range(max(0, c - 3), min(px.shape[1], c + 4)):
            if px[rr, cc, 3] < 128:
                continue
            d = [int(((p[2] - px[rr, cc, :3]) ** 2).sum()) for p in pal]
            k = int(np.argmin(d))
            far = (rr - r) ** 2 + (cc - c) ** 2
            if d[k] <= 20 ** 2 and (best is None or far < best[0]):
                best = (far, [pal[k][0], pal[k][1]])
    return best[1] if best else None


def harmonie(spots, now, prev_extra):
    prev = (prev_extra or {}).get("harmonie")
    same_spots = (prev_extra or {}).get("spotNames") == [s["name"] for s in spots]
    if prev and same_spots and all("t" in x for x in prev.get("spots", [])) and now.timestamp() - prev.get("fetched", 0) < HARMONIE_EVERY_H * 3600:
        log("HARMONIE: recent copy, not downloading")
        return prev
    import tarfile
    resp = requests.get(HARMONIE_URL, headers={"User-Agent": "Mozilla/5.0 KookForecast (satsfortrash.com)"}, timeout=120)
    resp.raise_for_status()
    pts = [near_shore(s) for s in spots]
    by_time = {}
    dirs = {}
    with tarfile.open(fileobj=io.BytesIO(resp.content), mode="r:*") as tar:
        for m in tar.getmembers():
            name = os.path.basename(m.name)
            if not name.startswith("down_"):
                continue
            stamp, _, code = name[5:].partition("_")
            code = code.rsplit(".", 1)[0]
            try:
                t = int(dt.datetime.fromisoformat(stamp).timestamp())
            except ValueError:
                continue
            if code == "direcc_viento_33":
                feats = json.load(tar.extractfile(m)).get("features", [])
                dirs[t] = [(f["geometry"]["coordinates"][0], f["geometry"]["coordinates"][1], f["properties"].get("ang_viento"))
                           for f in feats if f.get("geometry", {}).get("type") == "Point"]
                continue
            key = HARMONIE_FIELDS.get(code)
            if not key:
                continue
            dec = _tif_bands(tar.extractfile(m).read())
            if key == "t":
                by_time.setdefault(t, {})[key] = [_temp_at(dec, s["lat"], s["lon"]) for s in spots]
            else:
                by_time.setdefault(t, {})[key] = [_band_at(dec, la, lo) for la, lo in pts]
    times = sorted(by_time)
    if not times:
        raise RuntimeError("HARMONIE download had no maps")
    out_spots = []
    for i, (la, lo) in enumerate(pts):
        sp = {}
        for key in HARMONIE_FIELDS.values():
            sp[key] = [by_time[t].get(key, [None] * len(pts))[i] for t in times]
        d = []
        for t in times:
            pts_d = dirs.get(t) or []
            if not pts_d:
                d.append(None)
                continue
            x, y, a = min(pts_d, key=lambda q: (q[0] - lo) ** 2 + (q[1] - la) ** 2)
            d.append(None if a is None else (a + 180) % 360)   # the map's arrows point where the wind goes
        sp["d"] = d
        out_spots.append(sp)
    log("HARMONIE:", len(times), "hours from", iso(times[0]))
    return {"fetched": int(now.timestamp()), "run": times[0], "times": times, "spots": out_spots,
            "units": {"w": "km/h", "g": "km/h", "r": "mm/1h", "c": "%"}}


# ---------------------------------------------------------------- AEMET hourly forecast, La Oliva
LA_OLIVA = "35014"   # INE municipality code
AEMET_DIRS = {"N": 0, "NE": 45, "E": 90, "SE": 135, "S": 180, "SO": 225, "O": 270, "NO": 315}


def _anum(v):
    """AEMET numbers as text: '' = none, 'Ip' = trace of rain."""
    if v is None or str(v).strip() == "":
        return None
    if str(v).strip().lower() == "ip":
        return 0.05
    x = num(v)
    return None if x != x else x


def aemet_la_oliva():
    key = os.environ.get("AEMET_API_KEY", "").strip()
    if not key:
        return None
    r1 = requests.get(f"https://opendata.aemet.es/opendata/api/prediccion/especifica/municipio/horaria/{LA_OLIVA}",
                      params={"api_key": key}, headers=UA, timeout=60)
    j1 = r1.json()
    if not j1.get("datos"):
        raise RuntimeError(f"{j1.get('descripcion', 'no data')} (HTTP {r1.status_code})")
    data = json.loads(requests.get(j1["datos"], headers=UA, timeout=60).content.decode("iso-8859-15"))
    rows = {}
    for dia in (data[0].get("prediccion", {}).get("dia", []) if data else []):
        day = dia.get("fecha", "")[:10]

        def at(h):   # AEMET hours are local Canary time
            local = dt.datetime.fromisoformat(f"{day}T{int(h):02d}:00:00")
            return int(local.replace(tzinfo=CANARY).timestamp())
        for v in dia.get("vientoAndRachaMax", []):
            if "periodo" not in v:
                continue
            row = rows.setdefault(at(v["periodo"]), {})
            if "velocidad" in v:
                spd, dr = _anum((v.get("velocidad") or [None])[0]), (v.get("direccion") or [None])[0]
                row["kn"] = None if spd is None else r0(spd / 1.852)
                row["dir"] = AEMET_DIRS.get(dr)
            elif "value" in v:
                g = _anum(v.get("value"))
                row["gust"] = None if g is None else r0(g / 1.852)
        for v in dia.get("estadoCielo", []):
            if v.get("periodo"):
                rows.setdefault(at(v["periodo"]), {})["sky"] = v.get("descripcion")
        for v in dia.get("precipitacion", []):
            if v.get("periodo"):
                rows.setdefault(at(v["periodo"]), {})["rain"] = _anum(v.get("value"))
    ts = sorted(t for t in rows if rows[t].get("kn") is not None)
    if not ts:
        raise RuntimeError("La Oliva forecast had no wind")
    log("AEMET La Oliva:", len(ts), "hours")
    return {"name": "La Oliva", "t": ts, **{k: [rows[t].get(k) for t in ts] for k in ("kn", "gust", "dir", "sky", "rain")}}


# ---------------------------------------------------------------- live observations

def aemet():
    key = os.environ.get("AEMET_API_KEY", "").strip()
    if not key:
        log("AEMET_API_KEY not set: skipping AEMET stations")
        return []
    r1 = requests.get("https://opendata.aemet.es/opendata/api/observacion/convencional/todas",
                      params={"api_key": key}, headers=UA, timeout=60)
    j1 = r1.json()
    if not j1.get("datos"):
        raise RuntimeError(f"{j1.get('descripcion', 'no data')} (HTTP {r1.status_code})")
    r2 = requests.get(j1["datos"], headers=UA, timeout=120)
    data = json.loads(r2.content.decode("iso-8859-15"))
    s, w, n, e = OBS_BOX
    out = []
    for o in data:
        inbox = s <= o.get("lat", 0) <= n and w <= o.get("lon", 0) <= e and (o.get("alt") is None or o["alt"] <= OBS_MAX_ALT)
        if not (inbox or o.get("idema") in SPOT_STATIONS or o.get("idema") in AEMET_EXTRA_IDS) or o.get("idema") in DROPPED_IDS or o.get("vv") is None:
            continue
        t = str(o["fint"])
        if len(t) >= 5 and t[-5] in "+-" and t[-4:].isdigit():
            t = t[:-2] + ":" + t[-2:]
        elif not t.endswith("Z") and "+" not in t[10:]:
            t += "+00:00"
        out.append({"t": dt.datetime.fromisoformat(t.replace("Z", "+00:00")).timestamp(), "src": "AEMET",
                    "id": o["idema"], "name": o.get("ubi", o["idema"]), "lat": o["lat"], "lon": o["lon"],
                    "kn": o["vv"] * KN_PER_MS,              # AEMET vv / vmax are m/s
                    "gust": o["vmax"] * KN_PER_MS if o.get("vmax") is not None else None,
                    "dir": o.get("dv")})
    return out


# GRAFCAN: the Canary Islands Government's weather stations (free key, asked for by email). Their API follows the OGC SensorThings model:
# things = stations, locations = where they are (the name ends with the height: "Gran Canaria, Agaete, El Risco (109 m)"),
# observations_last/?thing=ID = the latest value of everything a station measures, with its name and unit.
GRAFCAN_API = "https://sensores.grafcan.es/api/v1.0/"
GRAFCAN_MAX_MINUTES = 2


def grafcan(now):
    import re
    key = os.environ.get("GRAFCAN_API_KEY", "").strip()
    if not key:
        log("GRAFCAN_API_KEY not set: skipping GRAFCAN stations")
        return []
    head = dict(UA, Accept="application/json", Authorization="Api-Key " + key)

    def ask(path):
        resp = requests.get(GRAFCAN_API + path, headers=head, timeout=30)
        resp.raise_for_status()
        return resp.json()

    def everything(what):
        out, path = [], f"{what}/?page_size=1000"
        for _ in range(20):
            j = ask(path)
            if isinstance(j, list):
                return j
            out += j.get("results") or []
            nxt = str(j.get("next") or "").replace("http://", "https://", 1)
            if not nxt.startswith(GRAFCAN_API):     # the key only goes to them
                break
            path = nxt[len(GRAFCAN_API):]
        return out

    where = {}
    for loc in everything("locations"):
        g = loc.get("location")
        try:
            g = json.loads(g) if isinstance(g, str) else g
            lon, lat = (g.get("coordinates") or g["geometry"]["coordinates"])[:2]
            where[loc["id"]] = (float(lat), float(lon), str(loc.get("name") or ""))
        except (AttributeError, KeyError, TypeError, ValueError):
            continue
    s, w, n, e = OBS_BOX
    todo = []
    for th in everything("things"):
        for ref in th.get("location_set") or []:
            m = re.search(r"(\d+)/?$", str(ref.get("id") if isinstance(ref, dict) else ref))
            p = where.get(int(m.group(1))) if m else None
            if p:
                alt = re.search(r"\((-?[\d.,]+)\s*m\)\s*$", p[2])
                sid = f"G{th['id']}"
                if s <= p[0] <= n and w <= p[1] <= e and (sid in SPOT_STATIONS or (alt and num(alt.group(1)) <= OBS_MAX_ALT)):
                    parts = [x.strip() for x in re.sub(r"\s*\([^()]*\)\s*$", "", p[2]).split(",")]
                    todo.append((th["id"], sid, "-".join(parts[1:]) or p[2], p[0], p[1]))   # without the island's name
                break
    out, failed, deadline = [], 0, dt.datetime.now(UTC) + dt.timedelta(minutes=GRAFCAN_MAX_MINUTES)
    for tid, sid, name, lat, lon in todo:
        if failed >= 4 or dt.datetime.now(UTC) > deadline:
            errors.append("GRAFCAN: slow or failing, some stations missing")
            break
        try:
            obs = (ask(f"observations_last/?thing={tid}") or {}).get("observations") or []
        except Exception as e_:
            log("GRAFCAN", sid, name, "failed:", short(e_))
            failed += 1
            continue
        got, when = {}, None
        for o in obs:
            q, v = str(o.get("name") or "").lower(), num(o.get("value"))
            if "wind" not in q or not np.isfinite(v):
                continue
            unit = str(o.get("unitOfMeasurement") or "").lower()
            if "dir" in q:
                if "avg" in q or "dir" not in got:
                    got["dir"] = r0(v % 360)
                continue
            if "speed" not in q:
                continue
            kn = v / 1.852 if "km" in unit else v if "kn" in unit else v * KN_PER_MS
            if "avg" in q:
                got["kn"], when = kn, o.get("resultTime")
            elif "max" in q:
                got["gust"] = kn
        if "kn" not in got or not when:
            continue
        t = dt.datetime.fromisoformat(str(when).replace(" ", "T").replace("Z", "+00:00"))
        t = (t if t.tzinfo else t.replace(tzinfo=UTC)).timestamp()
        if not 0 <= now.timestamp() - t < 6 * 3600:     # a station that stopped reporting
            continue
        # A reading every 10 minutes, but we ask once an hour: one from just before the hour counts as the hour's, like AEMET's
        hour = math.ceil(t / 3600) * 3600
        if hour - t <= 900 and hour <= now.timestamp():
            t = hour
        out.append({"t": t, "src": "GRAFCAN", "id": sid, "name": name, "lat": round(lat, 5), "lon": round(lon, 5),
                    "kn": got["kn"], "gust": got.get("gust"), "dir": got.get("dir")})
    log("GRAFCAN stations:", len(todo), "with wind now:", [(o["id"], o["name"]) for o in out])
    return out


def read_csv(path):
    if not os.path.exists(path):
        return []
    with open(path, newline="", encoding="utf-8") as f:
        return list(csv.DictReader(f))


def append_csv(path, cols, rows):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    new = not os.path.exists(path)
    with open(path, "a", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        if new:
            w.writerow(cols)
        w.writerows(rows)


def save_observations(obs):
    path = os.path.join(DATA, "log", "observations.csv")
    old = read_csv(path)
    seen = {(o["source"], o["station_id"], o["time_utc"]) for o in old}
    rows = []
    for o in sorted(obs, key=lambda o: o["t"]):
        k = (o["src"], o["id"], iso(o["t"]))
        if k in seen or not np.isfinite(o["kn"]):
            continue
        seen.add(k)
        rows.append([k[2], o["src"], o["id"], o["name"], o["lat"], o["lon"], r(o["kn"]),
                     "" if o["gust"] is None else r(o["gust"]), "" if o["dir"] is None else o["dir"]])
    append_csv(path, OBS_COLS, rows)
    log("observations: +", len(rows))
    return old + [dict(zip(OBS_COLS, map(str, row))) for row in rows]


SILENT_DAYS = 30   # a station or buoy that stops sending stays in the list this long, without readings: the page says it has no data


def recent_obs(all_rows, hours=36):
    cut = dt.datetime.now(UTC).timestamp() - hours * 3600
    old = cut - SILENT_DAYS * 86400
    groups = {}
    for o in all_rows:
        t = from_iso(o["time_utc"])
        if t < old or o["station_id"] in DROPPED_IDS:
            continue
        g = groups.setdefault((o["source"], o["station_id"]), {
            "src": o["source"], "id": o["station_id"], "name": o["station"],
            "lat": num(o["lat"]), "lon": num(o["lon"]), "last": 0, "series": []})
        g["last"] = max(g["last"], int(t))
        if t < cut:
            continue
        g["series"].append([int(t), num(o["wind_kn"]),
                            num(o["gust_kn"]) if o["gust_kn"] else None, num(o["dir"]) if o["dir"] else None])
    for g in groups.values():
        g["series"].sort()
    return list(groups.values())


def stations_from(all_rows, days=7):
    """The stations whose wind is compared with the models."""
    cut = dt.datetime.now(UTC).timestamp() - days * 86400
    st = {}
    for o in all_rows:
        if from_iso(o["time_utc"]) >= cut and o["station_id"] not in DROPPED_IDS:
            st[(o["source"], o["station_id"])] = {"src": o["source"], "id": o["station_id"],
                                                  "lat": num(o["lat"]), "lon": num(o["lon"])}
    s_, w, n, e = CAL_BOX
    return [s for s in st.values() if s["src"] == "AEMET" and (s_ <= s["lat"] <= n and w <= s["lon"] <= e or s["id"] in AEMET_EXTRA_IDS)]


# ---------------------------------------------------------------- Open-Meteo

def om_points(pts):
    return {"latitude": ",".join(f"{p[0]:.4f}" for p in pts), "longitude": ",".join(f"{p[1]:.4f}" for p in pts)}


def short(e):
    """One readable line per error for the page."""
    if isinstance(e, (requests.ConnectionError, requests.Timeout)):
        host = getattr(getattr(e, "request", None), "url", "") or ""
        host = urllib.parse.urlparse(host).hostname or "server"
        return f"{host} did not answer"
    if isinstance(e, requests.HTTPError) and e.response is not None:
        return f"HTTP {e.response.status_code}"
    return str(e)[:160]


class OMLimit(Exception):
    pass


OM_WAITS = [65, 65, 65]     # Open-Meteo also has a limit per minute, and every spot counts: wait for the next minute, three times at most per run


def om_get(url, params):
    import time
    while True:
        resp = requests.get(url, params=params, headers=UA, timeout=90)
        j = resp.json()
        if OM_WAITS and isinstance(j, dict) and "minutely" in str(j.get("reason", "")).lower():
            time.sleep(OM_WAITS.pop())
            continue
        break
    if resp.status_code != 200 or (isinstance(j, dict) and j.get("error")):
        reason = j.get("reason") if isinstance(j, dict) else f"HTTP {resp.status_code}"
        if "limit" in str(reason).lower() or resp.status_code == 429:
            raise OMLimit(reason)
        raise RuntimeError(reason)
    return j if isinstance(j, list) else [j]


def series(hourly, name, times):
    if not hourly or "time" not in hourly:
        return [None] * len(times)
    s = hourly.get(name)
    if s is None:
        k = next((k for k in hourly if k.startswith(name + "_")), None)
        s = hourly.get(k) if k else None
    if s is None:
        return [None] * len(times)
    idx = {t: i for i, t in enumerate(hourly["time"])}
    return [s[idx[t]] if t in idx else None for t in times]


def has_data(per):
    return any(v is not None for a in per for s in a for v in s)


def open_meteo(spots, stations, times):
    """Returns whatever it got before Open-Meteo's daily limit (shared by GitHub's servers) cut it off."""
    out, at_stations = {}, {}
    try:
        _open_meteo(spots, stations, times, out, at_stations)
    except OMLimit:
        errors.append("Open-Meteo: daily limit reached on GitHub's shared address, rest kept from earlier runs")
    return out, at_stations


def _open_meteo(spots, stations, times, out, at_stations):
    wind_pts = [(s["lat"], s["lon"]) for s in spots] + [(s["lat"], s["lon"]) for s in stations]
    wave_pts = [sea_point(s) for s in spots]
    common = {"timeformat": "unixtime", "forecast_days": FORECAST_DAYS + 1}
    out.update({"windModels": [], "waveModels": [], "wind": {}, "wave": {}, "tide": None})
    for m in WIND_MODELS:
        try:
            arr = om_get("https://api.open-meteo.com/v1/forecast", dict(common, **om_points(wind_pts), models=m,
                         hourly="wind_speed_10m,wind_gusts_10m,wind_direction_10m", wind_speed_unit="kn"))
            per = [[series(p.get("hourly"), v, times) for v in ("wind_speed_10m", "wind_gusts_10m", "wind_direction_10m")] for p in arr]
            if not has_data(per[:len(spots)]):
                raise RuntimeError("no data for this area")
            out["windModels"].append(m)
            out["wind"][m] = [[[r0(v) for v in s] for s in a] for a in per[:len(spots)]]
            at_stations[m] = per[len(spots):]
        except OMLimit:
            raise
        except Exception as e:
            errors.append(f"wind {m}: {short(e)}")
    wave_vars = ["swell_wave_height", "swell_wave_period", "swell_wave_direction",
                 "wave_height", "wave_period", "wave_direction", "wind_wave_height",
                 "wind_wave_period", "wind_wave_direction",
                 "secondary_swell_wave_height", "secondary_swell_wave_period", "secondary_swell_wave_direction"]   # same order as the page
    for m in WAVE_MODELS:
        try:
            arr = om_get("https://marine-api.open-meteo.com/v1/marine", dict(common, **om_points(wave_pts), models=m,
                         hourly=",".join(wave_vars)))
            per = [[series(p.get("hourly"), v, times) for v in wave_vars] for p in arr]
            if not has_data(per):
                raise RuntimeError("no data for this area")
            # ECMWF's open wave data has no swell split, only total sea: use that, and say so in the label.
            total = False
            for a in per:
                if not any(v is not None for v in a[0]) and any(v is not None for v in a[3]):
                    a[0], a[1], a[2] = a[3], a[4], a[5]
                    total = True
            if total:
                out.setdefault("labels", {})[m] = WAVE_MODELS[m] + " (total)"
            out["waveModels"].append(m)
            out["wave"][m] = [[[r0(v) if k in (1, 2, 4, 5, 7, 8, 10, 11) else r(v) for v in s] for k, s in enumerate(a)] for a in per]
        except OMLimit:
            raise
        except Exception as e:
            errors.append(f"wave {m}: {short(e)}")
    try:
        arr = om_get("https://marine-api.open-meteo.com/v1/marine", dict(common, **om_points(wave_pts), hourly="sea_level_height_msl"))
        out["tide"] = [[r(v, 2) for v in series(p.get("hourly"), "sea_level_height_msl", times)] for p in arr]
    except OMLimit:
        raise
    except Exception as e:
        errors.append(f"tide model: {short(e)}")
    return out, at_stations


def log_due(now):
    """The log time (08/14/20 UTC) this run should cover, or None. A run that GitHub starts late still counts."""
    for h in LOG_RUN_HOURS_UTC:
        t = now.replace(hour=h, minute=0, second=0, microsecond=0)
        if t <= now < t + dt.timedelta(hours=3):
            return t
    return None


def last_logged_run(name="forecasts.csv"):
    path = os.path.join(DATA, "log", name)
    if not os.path.exists(path) or os.path.getsize(path) < 10:
        return 0
    with open(path, "rb") as f:
        f.seek(max(0, os.path.getsize(path) - 4096))
        last = f.read().decode("utf-8", "ignore").strip().split("\n")[-1].split(",")[0]
    try:
        return from_iso(last)
    except ValueError:
        return 0


def log_forecasts(at_stations, stations, times, now):
    due = log_due(now)
    if not due or last_logged_run() >= due.timestamp():
        return
    base = int(now.replace(minute=0, second=0, microsecond=0).timestamp())
    path = os.path.join(DATA, "log", "forecasts.csv")
    rows = []
    for m, per in at_stations.items():
        for st, a in zip(stations, per):
            for k, t in enumerate(times):
                lead = (t - base) // 3600
                if lead < 0 or lead > LOG_MAX_LEAD or lead % LOG_STEP or a[0][k] is None:
                    continue
                rows.append([iso(base), m, st["src"], st["id"], iso(t), lead, r(a[0][k]),
                             "" if a[1][k] is None else r(a[1][k]), "" if a[2][k] is None else r0(a[2][k])])
    append_csv(path, FC_COLS, rows)
    log("forecast log: +", len(rows))


CHECK_LEADS = (0, 2, 4, 6)
CHECK_COLS = ["run_utc", "source", "station_id", "valid_utc", "lead_h", "wind_kn", "dir"]


def log_station_check(now, all_rows):
    """ECMWF's wind at every station of the islands for the next hours, 3 times a day. Against observations.csv, and against the stations
    nearby, it tells which ones are exposed, sheltered (low, but moving with the others: they show the wind shadow) or no use (on their own)."""
    due = log_due(now)
    if not due or last_logged_run("station_check.csv") >= due.timestamp():
        return
    cut, st = now.timestamp() - 86400, {}
    for o in all_rows:
        if from_iso(o["time_utc"]) >= cut and o["station_id"] not in DROPPED_IDS:
            st[(o["source"], o["station_id"])] = (num(o["lat"]), num(o["lon"]))
    if not st:
        return
    base = int(now.replace(minute=0, second=0, microsecond=0).timestamp())
    times = [base + h * 3600 for h in CHECK_LEADS]
    arr = om_get("https://api.open-meteo.com/v1/forecast", dict(om_points(list(st.values())), timeformat="unixtime", forecast_days=2,
                 models="ecmwf_ifs", hourly="wind_speed_10m,wind_direction_10m", wind_speed_unit="kn"))
    rows = []
    for (src, sid), p in zip(st, arr):
        kn, d = (series(p.get("hourly"), v, times) for v in ("wind_speed_10m", "wind_direction_10m"))
        rows += [[iso(base), src, sid, iso(t), h, r(kn[k]), "" if d[k] is None else r0(d[k])] for k, (h, t) in enumerate(zip(CHECK_LEADS, times)) if kn[k] is not None]
    append_csv(os.path.join(DATA, "log", "station_check.csv"), CHECK_COLS, rows)
    log("station check log: +", len(rows))


def log_wave_forecasts(now):
    """What each wave model says at the buoys, to compare later with what the buoys measured (buoys.csv).
    Only the log is written: nothing here reaches the page."""
    due = log_due(now)
    if not due:
        return
    done = {o["model"] for o in read_csv(os.path.join(DATA, "log", "wave_forecasts.csv")) if from_iso(o["run_utc"]) >= due.timestamp()}
    todo = [m for m in WAVE_MODELS if m not in done]   # a model that didn't answer (ECMWF often times out) is asked again in the next two hourly runs
    if not todo:
        return
    buoys = {}   # latest known position of each buoy
    for o in read_csv(os.path.join(DATA, "log", "buoys.csv")):
        buoys[o["station_id"]] = (float(o["lat"]), float(o["lon"]))
    if not buoys:
        return
    base = int(now.replace(minute=0, second=0, microsecond=0).timestamp())
    times = [base + h * 3600 for h in range(0, LOG_MAX_LEAD + 1, LOG_STEP)]
    # The buoys report the peak period. Some models only give the mean one, so both are kept apart.
    names = ["wave_height", "wave_period", "wave_peak_period", "wave_direction"]
    base_params = dict(om_points(list(buoys.values())), timeformat="unixtime", forecast_days=LOG_MAX_LEAD // 24 + 1)
    rows = []
    url, no_peak = "https://marine-api.open-meteo.com/v1/marine", [n for n in names if n != "wave_peak_period"]
    for m in todo:
        try:
            arr = om_get(url, dict(base_params, models=m, hourly=",".join(no_peak)))
        except OMLimit:
            wave_log.append(f"{m}: daily limit")
            break
        except Exception as e:
            wave_log.append(f"{m}: {e!r}"[:300])
            continue
        if m.startswith("ecmwf"):   # only ECMWF has the peak period. Asked on its own, so it can't spoil the rest
            try:
                for p, q in zip(arr, om_get(url, dict(base_params, models=m, hourly="wave_peak_period"))):
                    p["hourly"]["wave_peak_period"] = series(q.get("hourly"), "wave_peak_period", p["hourly"]["time"])
            except Exception as e:
                wave_log.append(f"{m} peak: {e!r}"[:300])
        before = len(rows)
        for sid, p in zip(buoys, arr):
            hs, per, peak, d = (series(p.get("hourly"), n, times) for n in names)
            for k, t in enumerate(times):
                if hs[k] is not None:
                    rows.append([iso(base), m, sid, iso(t), (t - base) // 3600, r(hs[k], 2)]
                                + ["" if x[k] is None else r(x[k]) for x in (per, peak)] + ["" if d[k] is None else r0(d[k])])
        if len(rows) == before:
            wave_log.append(f"{m}: no data at the buoys")
    if rows:
        append_csv(os.path.join(DATA, "log", "wave_forecasts.csv"), WFC_COLS, rows)
    log("wave forecast log: +", len(rows), wave_log)


PARTS_MAX_LEAD = 72
PARTS_COLS = ["run_utc", "model", "place", "valid_utc", "lead_h", "total_m", "total_s", "total_dir", "swell1_m", "swell1_s", "swell1_dir",
              "swell2_m", "swell2_s", "swell2_dir", "windsea_m", "windsea_s", "windsea_dir"]
PARTS_ORDER = [3, 4, 5, 0, 1, 2, 9, 10, 11, 6, 7, 8]     # from the page's order (swell 1, total, wind sea, swell 2) to the columns above


def log_wave_parts(now, spots, om, times, puertos):
    """Everything each wave model says (total sea, both swells, wind sea), 3 times a day: at the buoys, to check with real data
    which swell to show first and whose period to trust; and at three spots (north, west, east), to compare with other sites and what we see."""
    due = log_due(now)
    if not due or last_logged_run("wave_parts.csv") >= due.timestamp():
        return
    base = int(now.replace(minute=0, second=0, microsecond=0).timestamp())
    leads = [h for h in range(0, PARTS_MAX_LEAD + 1, LOG_STEP) if h <= 24 or h % 6 == 0]
    rows = []

    def add(model, place, tms, series_):
        idx = {t: i for i, t in enumerate(tms)}
        for h in leads:
            i = idx.get(base + h * 3600)
            if i is None:
                continue
            vals = [series_[j][i] if j < len(series_) else None for j in PARTS_ORDER]
            if any(v is not None for v in vals):
                rows.append([iso(base), model, place, iso(base + h * 3600), h] + ["" if v is None else v for v in vals])
    names = [s["name"] for s in spots]
    picked = [i for i, n in enumerate(names) if any(w in n.lower() for w in ("maja", "cotillo", "burro"))] or list(range(min(3, len(names))))
    for i in picked:
        for m, per in (om.get("wave") or {}).items():
            if i < len(per):
                add(m, names[i], times, per[i])
        if puertos and i < len(puertos.get("spots", [])):
            add("puertos", names[i], puertos["times"], puertos["spots"][i])
    buoys = {}
    for o in read_csv(os.path.join(DATA, "log", "buoys.csv")):
        buoys[o["station_id"]] = (float(o["lat"]), float(o["lon"]))
    kinds = ("swell_wave", "wave", "wind_wave", "secondary_swell_wave")
    names12 = [f"{k}_{v}" for k in kinds for v in ("height", "period", "direction")]
    for m in ("meteofrance_wave", "ncep_gfswave016"):     # the ones that split the sea; ECMWF's total is in wave_forecasts.csv
        if not buoys:
            break
        try:
            arr = om_get("https://marine-api.open-meteo.com/v1/marine", dict(om_points(list(buoys.values())), timeformat="unixtime",
                         forecast_days=PARTS_MAX_LEAD // 24 + 1, models=m, hourly=",".join(names12)))
            tms = [base + h * 3600 for h in leads]
            for sid, p in zip(buoys, arr):
                add(m, "buoy " + sid, tms, [[r(v, 0 if "direction" in n else 2) for v in series(p.get("hourly"), n, tms)] for n in names12])
        except Exception as e:
            wave_log.append(f"parts {m}: {e!r}"[:300])
            if isinstance(e, OMLimit):
                break
    if rows:
        append_csv(os.path.join(DATA, "log", "wave_parts.csv"), PARTS_COLS, rows)
    log("wave parts log: +", len(rows))


# ---------------------------------------------------------------- netCDF helpers

def download(path_or_url, timeout=40, tries=2):
    """Puertos' server sometimes answers 502/503/504 or hangs: retry once, with a short timeout."""
    import time
    url = path_or_url if path_or_url.startswith("http") else THREDDS + "/" + path_or_url
    for attempt in range(tries):
        try:
            resp = requests.get(url, headers=UA, timeout=timeout)
            if resp.status_code == 404:
                return None
            if resp.status_code < 500:
                resp.raise_for_status()
                return resp.content
            err = RuntimeError(f"HTTP {resp.status_code}")
        except requests.RequestException as e:
            err = e
        if attempt + 1 < tries:
            time.sleep(5)
    raise err


_nc_paths = {}   # temp file of each open dataset (an attribute on the dataset would be written into the file)


def open_nc(content):
    from netCDF4 import Dataset
    f = tempfile.NamedTemporaryFile(suffix=".nc", delete=False)
    f.write(content)
    f.close()
    ds = Dataset(f.name, "r")
    _nc_paths[id(ds)] = f.name
    return ds


def close_nc(ds):
    path = _nc_paths.pop(id(ds), None)
    ds.close()
    if path:
        os.unlink(path)


def find_var(ds, standard_names=(), names=()):
    for v in ds.variables.values():
        if getattr(v, "standard_name", None) in standard_names:
            return v
    low = {k.lower(): v for k, v in ds.variables.items()}
    for n in names:
        if n.lower() in low:
            return low[n.lower()]
    return None


def coords(ds):
    lat = find_var(ds, ("latitude",), ("latitude", "lat", "nav_lat"))
    lon = find_var(ds, ("longitude",), ("longitude", "lon", "nav_lon"))
    if lat is None or lon is None:
        raise RuntimeError("no lat/lon in file; variables: " + ", ".join(ds.variables))
    la, lo = np.asarray(lat[:], float), np.asarray(lon[:], float)
    if la.ndim == 1 and lo.ndim == 1:
        lo, la = np.meshgrid(lo, la)
    return la, lo


def field(v):
    """2-D (lat, lon) array of the first time step, NaN where masked."""
    a = np.ma.filled(np.ma.asarray(v[:], dtype=float), np.nan)
    while a.ndim > 2:
        a = a[0]
    return a


def nearest_valid(la, lo, valid, lat, lon):
    d = (la - lat) ** 2 + ((lo - lon) * math.cos(math.radians(lat))) ** 2
    d = np.where(valid, d, np.inf)
    i = int(np.argmin(d))
    if not np.isfinite(d.flat[i]):
        return None
    return np.unravel_index(i, la.shape)


# ---------------------------------------------------------------- Puertos regional wave model

def latest_wave_base(now):
    """Newest run (00 or 12 UTC) whose first forecast hour is already on the server."""
    base = now.replace(minute=0, second=0, microsecond=0)
    base = base.replace(hour=12 if base.hour >= 12 else 0)
    for _ in range(6):
        name = wave_name(base + dt.timedelta(hours=1), base)
        r_ = requests.head(f"{THREDDS}/wave_regional_can/HOURLY/{name}", headers=UA, timeout=20)
        if r_.status_code == 200:
            return base
        base -= dt.timedelta(hours=12)
    raise RuntimeError("no recent Puertos wave run found")


def wave_name(valid, base):
    return f"HW-{valid:%Y%m%d%H}-B{base:%Y%m%d%H}-FC.nc"


def puertos_waves(spots, now, base):
    log("Puertos wave run", base)
    pts = [sea_point(s) for s in spots]
    times, rows = [], [[[] for _ in range(12)] for _ in spots]
    cells = None
    start = max(base, now.replace(minute=0, second=0, microsecond=0) - dt.timedelta(hours=3))
    t = start
    skipped, in_a_row = 0, 0
    deadline = dt.datetime.now(UTC) + dt.timedelta(minutes=PUERTOS_MAX_MINUTES)
    while t <= base + dt.timedelta(hours=WAVE_HOURS):
        # A slow or failing server must not hold up the whole run: keep what we have and stop.
        if dt.datetime.now(UTC) > deadline or in_a_row >= 4:
            log("Puertos waves: stopping early (slow server); hours kept:", len(times))
            if not times:
                raise RuntimeError("Puertos server too slow or down")
            break
        try:
            content = download(f"wave_regional_can/HOURLY/{wave_name(t, base)}")
        except Exception as e:     # one bad hour shouldn't lose the whole run
            log("Puertos wave file skipped:", wave_name(t, base), repr(e))
            content, skipped, in_a_row = None, skipped + 1, in_a_row + 1
        if content is None:
            t += dt.timedelta(hours=1)
            continue
        in_a_row = 0
        ds = open_nc(content)
        try:
            # Checked against the file header: primary swell is VHM0_SW1 / VSMC_SW1 / VMDR_SW1
            # (same meaning as the other swell rows); fall back to total sea if a file lacks it.
            hs = find_var(ds, ("sea_surface_primary_swell_significant_wave_height",), ("VHM0_SW1",)) \
                or find_var(ds, ("sea_surface_spectral_significant_wave_height",), ("VHM0",))
            tp = find_var(ds, ("sea_surface_primary_swell_mean_period_spectral_second_frequency_moment",), ("VSMC_SW1",)) \
                or find_var(ds, ("sea_surface_wave_period_at_spectral_density_maximum",), ("VTPK",))
            di = find_var(ds, ("sea_surface_primary_swell_from_mean_direction",), ("VMDR_SW1",)) \
                or find_var(ds, ("sea_surface_wave_from_mean_direction",), ("VMDR",))
            if hs is None:
                raise RuntimeError("no wave height variable; variables: " + ", ".join(ds.variables))
            H = field(hs)
            # The rest of the file, in the page's order: total sea, wind sea, secondary swell (height, period, direction)
            more = [find_var(ds, (), (n + suffix,)) for suffix in ("", "_WS", "_SW2") for n in ("VHM0", "VSMC", "VMDR")]
            M = [field(v) if v is not None else None for v in more]
            if cells is None:
                la, lo = coords(ds)
                cells = [nearest_valid(la, lo, np.isfinite(H), p[0], p[1]) for p in pts]
                log("wave variables:", [v.name for v in (hs, tp, di) if v is not None])
            P = field(tp) if tp is not None else None
            D = field(di) if di is not None else None
            times.append(int(t.timestamp()))
            for i, c in enumerate(cells):
                rows[i][0].append(r(H[c]) if c else None)
                rows[i][1].append(r(P[c], 0) if c and P is not None else None)
                rows[i][2].append(r(D[c], 0) if c and D is not None else None)
                for j, F in enumerate(M):
                    rows[i][3 + j].append(r(F[c], 1 if j % 3 == 0 else 0) if c and F is not None else None)
        finally:
            close_nc(ds)
        t += dt.timedelta(hours=1)
    if not times:
        raise RuntimeError("Puertos wave files not readable")
    if skipped:
        log("Puertos wave hours skipped:", skipped)
    return {"model": "Puertos del Estado", "run": int(base.timestamp()), "times": times, "spots": rows}


# ---------------------------------------------------------------- tide gauge

def tide_gauge(now):
    series = []
    for day in (now - dt.timedelta(days=1), now):
        path = TIDE_FILE.format(Y=f"{day:%Y}", m=f"{day:%m}", d=f"{day:%d}")
        content = download(path)
        if content is None:
            continue
        in_a_row = 0
        ds = open_nc(content)
        try:
            # Checked against the file header: SLEV in metres (harbour local datum), 2 Hz,
            # TIME in days since 1950, SLEV_QC = 1 for good data.
            lvl = find_var(ds, ("sea_surface_height_above_sea_level",), ("SLEV",))
            tv = find_var(ds, ("time",), ("TIME", "time"))
            qc = ds.variables.get("SLEV_QC")
            if lvl is None or tv is None:
                raise RuntimeError("tide file variables: " + ", ".join(ds.variables))
            from netCDF4 import num2date
            ts = num2date(tv[:], tv.units, getattr(tv, "calendar", "standard"),
                          only_use_cftime_datetimes=False, only_use_python_datetimes=True)
            vals = np.ma.filled(np.ma.asarray(lvl[:], dtype=float), np.nan).reshape(len(ts), -1)[:, 0]
            if qc is not None:
                good = np.ma.filled(np.ma.asarray(qc[:]), 0).reshape(len(ts), -1)[:, 0] == 1
                vals = np.where(good, vals, np.nan)
            units = getattr(lvl, "units", "m")
            scale = 0.01 if units.lower() in ("cm", "centimeters") else (0.001 if units.lower() in ("mm",) else 1.0)
            for when, v in zip(ts, vals):
                if np.isfinite(v):
                    series.append((when.replace(tzinfo=UTC).timestamp(), (-v if TIDE_INVERT else v) * scale))
        finally:
            close_nc(ds)
    if not series:
        raise RuntimeError("no tide gauge data")
    # 10-minute means over the last 24 h
    cut = now.timestamp() - 24 * 3600
    buckets = {}
    for ts_, v in series:
        if cut <= ts_ <= now.timestamp():
            buckets.setdefault(int(ts_ // 600) * 600, []).append(v)
    out = [[k, round(float(np.mean(v)), 3)] for k, v in sorted(buckets.items())]
    return {"name": TIDE_NAME, "lat": TIDE_POS[0], "lon": TIDE_POS[1], "src": "Puertos del Estado", "series": out}


def log_tide_gauge(tide):
    """Keep every 10-min mean. The first and last of the window may be half-filled: the last one is saved next run."""
    path = os.path.join(DATA, "log", "tidegauge.csv")
    seen = {o["time_utc"] for o in read_csv(path)}
    rows = [[iso(t), v] for t, v in tide["series"][1:-1] if iso(t) not in seen]
    append_csv(path, ["time_utc", "level_m"], rows)
    log("tide gauge log: +", len(rows))


# ---------------------------------------------------------------- official tides (IHM)
# The navy's tide tables ("Anuario de Mareas"): every high and low of the year, in UTC, metres above the harbour's
# chart zero. Corralejo is not in the API; its official times are Puerto del Rosario's minus 7-8 min (the page does that).
# Tides are astronomy, so each year is downloaded once and kept in tides/. Next year's file is fetched in December.
IHM_URL = "https://ideihm.covam.es/api-ihm/getmarea"
IHM_NAME = "ptorosario"
IHM_PORTS = {"arrecife": 53, "ptorosario": 54, "morrojable": 55, "ptolaluz": 56, "arinaga": 57, "pasitoblanco": 58, "ptolasnieves": 59, "stacruztenerife": 60,
             "ptocruz": 62, "loscristianos": 63, "granadilla": 64, "sansebastiangomera": 65, "stacruzpalma": 66, "ptolaestaca": 67}
PORTS_MAX_MINUTES = 3     # time per run to download the other harbours' tables: what's missing is asked in the next runs
COEF_URL = "https://armada.defensa.gob.es/ihm/Documentacion/Mareas/docs/coeficientes_{Y}.pdf"
TIDES_BACK_D, TIDES_AHEAD_D = 3, 17     # days sent to the page (enough to find the next springs or neaps)


def _get_es(url, **k):
    """Some Spanish government sites use a certificate that is not in Python's list: these are public tables, so use http then."""
    try:
        resp = requests.get(url, headers=UA, timeout=60, **k)
    except requests.exceptions.SSLError:
        resp = requests.get(url.replace("https://", "http://", 1), headers=UA, timeout=60, **k)
    resp.raise_for_status()
    return resp


def tide_year(year, port=IHM_NAME, download_it=True):
    """[[time, height, 1 = high / 0 = low], ...] for the whole year. Returns (list, was it downloaded now)."""
    path = os.path.join(DATA, "tides", f"{port}_{year}.json")
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)["tides"], False
    except (OSError, ValueError, KeyError):
        pass
    if not download_it:
        return None, False
    out = []
    for month in range(1, 13):
        j = _get_es(IHM_URL, params={"request": "gettide", "id": IHM_PORTS[port], "format": "json", "month": f"{year}{month:02d}"}).json()
        for e in j["mareas"]["datos"]["marea"]:
            t = dt.datetime.strptime(f"{e['fecha']} {e['hora'][:5]}", "%Y-%m-%d %H:%M").replace(tzinfo=UTC)
            out.append([int(t.timestamp()), round(num(e["altura"]), 3), 1 if e["tipo"].lower().startswith("pl") else 0])
    out.sort()
    # Save it only if it is a sound full year: highs and lows taking turns, 4-9 h apart, no missing stretch
    good = len(out) > 1350 and all(a[2] != b[2] and 4 * 3600 < b[0] - a[0] < 9 * 3600 and (a[1] > b[1]) == (a[2] == 1)
                                   for a, b in zip(out, out[1:]))
    if not good:
        raise RuntimeError(f"tide table for {port} {year} incomplete")
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        json.dump({"port": port, "year": year, "src": "Instituto Hidrografico de la Marina", "tides": out}, f, separators=(",", ":"))
    log("official tides:", port, year, "saved,", len(out), "tides")
    return out, True


def _clusters(xs, gap):
    """Centres of groups of nearby positions (the PDF table's columns and rows)."""
    xs, groups = sorted(xs), []
    for x in xs:
        if groups and x - groups[-1][-1] <= gap:
            groups[-1].append(x)
        else:
            groups.append([x])
    return [sum(g) / len(g) for g in groups]


def parse_coefs(words, year):
    """Coefficients from the PDF's words [(text, x, y)]. Table: a row per day; per month, two columns (0 h and 12 h UTC);
    January-June and July-December are two blocks, side by side or one under the other."""
    import calendar
    import re
    cells = [(float(w.replace(",", ".")), x, y) for w, x, y in words if re.fullmatch(r"[01][.,]\d\d", w)]
    if len(cells) < 700:
        raise RuntimeError("coefficients table not readable")
    cols, rows = _clusters([c[1] for c in cells], 4), _clusters([c[2] for c in cells], 3)
    if (len(cols), len(rows)) not in ((24, 31), (12, 62)):
        raise RuntimeError(f"coefficients table has another layout ({len(cols)} x {len(rows)})")
    out = {}
    for v, x, y in cells:
        c = min(range(len(cols)), key=lambda i: abs(cols[i] - x))
        r_ = min(range(len(rows)), key=lambda i: abs(rows[i] - y))
        month, day = c // 2 + 1 + (6 if r_ >= 31 else 0), r_ % 31 + 1
        if day > calendar.monthrange(year, month)[1]:
            raise RuntimeError("coefficients table does not match the calendar")
        out.setdefault(f"{year}-{month:02d}-{day:02d}", [None, None])[c % 2] = int(round(v * 100))
    return out


def coefs_fit(coefs, tides):
    """Do the coefficients rise and fall with the official tide range? (catches a table read in the wrong order)"""
    days = {}
    for a, b in zip(tides, tides[1:]):
        days.setdefault(iso(a[0])[:10], []).append(abs(a[1] - b[1]))
    pairs = [(np.mean([v for v in coefs[d] if v is not None]), np.mean(days[d])) for d in coefs if d in days]
    return len(pairs) > 350 and float(np.corrcoef(np.array(pairs).T)[0, 1]) > 0.9


def tide_coefs(year, tides, try_now):
    path = os.path.join(DATA, "tides", f"coef_{year}.json")
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        pass
    if not try_now:
        return {}
    try:
        try:
            import pdfplumber
        except ImportError:   # needed only once a year, so it is not in the workflow's install step
            import subprocess
            subprocess.run([sys.executable, "-m", "pip", "install", "--quiet", "pdfplumber"], check=True, timeout=180)
            import pdfplumber
        with pdfplumber.open(io.BytesIO(_get_es(COEF_URL.format(Y=year)).content)) as pdf:
            words = [(w["text"], (w["x0"] + w["x1"]) / 2, (w["top"] + w["bottom"]) / 2) for w in pdf.pages[0].extract_words()]
        coefs = parse_coefs(words, year)
        if not coefs_fit(coefs, tides):
            raise RuntimeError("coefficients do not follow the tide range: not used")
    except Exception as e:   # only the coefficient is lost: the page hides it
        log("tide coefficients", year, "failed:", repr(e))
        return {}
    with open(path, "w", encoding="utf-8") as f:
        json.dump(coefs, f, separators=(",", ":"))
    log("tide coefficients:", year, "saved,", len(coefs), "days")
    return coefs


def official_tides(now):
    a, b = now - dt.timedelta(days=TIDES_BACK_D), now + dt.timedelta(days=TIDES_AHEAD_D)
    tides, coefs, ranges = [], {}, []
    years = sorted({now.year, a.year, b.year} | ({now.year + 1} if now.month == 12 else set()))
    for y in years:
        try:
            t, fresh = tide_year(y)
        except Exception as e:
            if y == now.year:
                raise
            log("official tides", y, "failed:", repr(e))   # the neighbouring year: try again next run
            continue
        tides += t
        coefs.update(tide_coefs(y, t, fresh or now.hour == 4))   # a failed PDF is tried again once a day
        if y == now.year:
            ranges = [abs(p[1] - q[1]) for p, q in zip(t, t[1:])]
    lo, hi = a.timestamp(), b.timestamp()
    days = {iso(t)[:10] for t in range(int(lo), int(hi), 86400)}
    return {"port": IHM_NAME, "src": "IHM", "tides": [x for x in tides if lo <= x[0] <= hi],
            "coef": {d: c for d, c in coefs.items() if d in days},
            "neap": r(np.percentile(ranges, 30), 2), "spring": r(np.percentile(ranges, 70), 2)}   # this year's small and big ranges


def port_tides(now, ports):
    """The same tables for the other islands' harbours: {port: {tides, neap, spring}}. The coefficient is the same for all of them."""
    a, b = now - dt.timedelta(days=TIDES_BACK_D), now + dt.timedelta(days=TIDES_AHEAD_D)
    years = sorted({now.year, a.year, b.year} | ({now.year + 1} if now.month == 12 else set()))
    deadline = dt.datetime.now(UTC) + dt.timedelta(minutes=PORTS_MAX_MINUTES)
    asking, have = True, {}
    for y in sorted(years, key=lambda y: (y != now.year, y)):     # this year first, for every harbour
        for p in ports:
            try:
                t, _ = tide_year(y, p, asking and dt.datetime.now(UTC) < deadline)
            except Exception as e:
                log("official tides", p, y, "failed:", repr(e))
                asking, t = isinstance(e, RuntimeError), None     # the server is down: don't insist in this run
            if t:
                have.setdefault(p, {})[y] = t
    out, lo, hi = {}, a.timestamp(), b.timestamp()
    for p, by in have.items():
        if now.year not in by:
            continue
        ranges = [abs(x[1] - z[1]) for x, z in zip(by[now.year], by[now.year][1:])]
        out[p] = {"tides": [x for y in sorted(by) for x in by[y] if lo <= x[0] <= hi],
                  "neap": r(np.percentile(ranges, 30), 2), "spring": r(np.percentile(ranges, 70), 2)}
    log("official tides: harbours ready", len(out), "of", len(ports))
    return out


# ---------------------------------------------------------------- buoys (Puertos del Estado, Portus)
# Portus' own web-app API: not documented, so it may change without notice. Format checked against
# the code and test data of an open-source project that reads it (github.com/michaelnisi/patrol).

PORTUS_API = "https://portus.puertos.es/portussvr/api"
BUOY_CENTRE = (28.72, -13.90)        # north Fuerteventura
BUOY_MAX_KM = 350                    # logged: all the Canary Islands buoys (Gran Canaria, Las Palmas Este, Santa Cruz de Tenerife, Tenerife Sur)
BUOY_MAX = 8
BUOY_COLS = ["time_utc", "station_id", "station", "lat", "lon", "hs_m", "hmax_m", "tp_s", "dir", "wind_kn", "wind_dir"]
BUOY_RAW_COLS = ["time_utc", "station_id", "station", "values"]


def km(a, b):
    la1, lo1, la2, lo2 = map(math.radians, (a[0], a[1], b[0], b[1]))
    h = math.sin((la2 - la1) / 2) ** 2 + math.cos(la1) * math.cos(la2) * math.sin((lo2 - lo1) / 2) ** 2
    return 12742 * math.asin(math.sqrt(h))


def portus_reading(sid):
    resp = requests.post(f"{PORTUS_API}/lastData/station/{sid}", params={"locale": "en"}, json=["WAVE", "WIND"],
                         headers=dict(UA, Accept="application/json"), timeout=30)
    resp.raise_for_status()
    j = resp.json()
    vals = {}
    for d in j.get("datos", []):
        if d.get("valor") is None or d.get("averia") or not d.get("factor"):
            continue
        try:
            vals[d["nombreColumna"]] = float(d["valor"]) / float(d["factor"])
        except (TypeError, ValueError, KeyError):
            pass
    t = dt.datetime.strptime(j["fecha"][:19], "%Y-%m-%d %H:%M:%S").replace(tzinfo=UTC).timestamp()
    return t, vals


def fetch_buoys():
    resp = requests.get(f"{PORTUS_API}/estaciones/rt/WAVE", params={"locale": "en"},
                        headers=dict(UA, Accept="application/json"), timeout=30)
    resp.raise_for_status()
    near = []
    for st in resp.json():
        try:
            d = km(BUOY_CENTRE, (st["latitud"], st["longitud"]))
        except (KeyError, TypeError):
            continue
        if "propaga" in str(st.get("nombre")).lower():   # a model propagated to a port, not a real buoy
            continue
        if st.get("disponible") and d <= BUOY_MAX_KM:
            near.append((d, st))
    near.sort(key=lambda x: x[0])
    log("Portus buoys within", BUOY_MAX_KM, "km:", [(st["nombre"], round(d)) for d, st in near])
    rows, raw, failed = [], [], 0
    for d, st in near[:BUOY_MAX]:
        try:
            t, v = portus_reading(st["id"])
        except Exception as e:
            log("buoy", st["id"], "failed:", repr(e))
            failed += 1
            continue
        if v:
            raw.append([iso(t), str(st["id"]), st["nombre"], json.dumps({k: round(x, 3) for k, x in sorted(v.items())}, separators=(",", ":"))])
        if "hm0" not in v:
            continue
        rows.append([iso(t), str(st["id"]), st["nombre"], st["latitud"], st["longitud"], r(v["hm0"], 2),
                     r(v["hmax"], 2) if "hmax" in v else "", r(v["tp"]) if "tp" in v else "",
                     r0(v["dmd"]) if "dmd" in v else "",
                     r(v["vv_md"] * KN_PER_MS) if "vv_md" in v else "", r0(v["dv_md"]) if "dv_md" in v else ""])
    if near and not rows and failed:
        raise RuntimeError("no buoy reading could be fetched")
    # Each run gets only the latest reading, so keep them all in the log and show the last 24 h from there.
    path = os.path.join(DATA, "log", "buoys.csv")
    old = read_csv(path)
    seen = {(o["station_id"], o["time_utc"]) for o in old}
    new = [row for row in rows if (row[1], row[0]) not in seen]
    append_csv(path, BUOY_COLS, new)
    log("buoys: +", len(new))
    path = os.path.join(DATA, "log", "buoys_raw.csv")
    seen = {(o["station_id"], o["time_utc"]) for o in read_csv(path)}
    append_csv(path, BUOY_RAW_COLS, [row for row in raw if (row[1], row[0]) not in seen])


def buoy_series():
    """Last 24 h of every buoy, from the log (so it still shows when Portus is down)."""
    cut = dt.datetime.now(UTC).timestamp() - 24 * 3600
    out = {}
    for o in read_csv(os.path.join(DATA, "log", "buoys.csv")):
        t = from_iso(o["time_utc"])
        if t < cut - SILENT_DAYS * 86400:
            continue
        b = out.setdefault(o["station_id"], {"id": o["station"], "sid": o["station_id"], "lat": num(o["lat"]), "lon": num(o["lon"]),
                                             "src": "Puertos del Estado", "last": 0, "series": []})
        b["last"] = max(b["last"], int(t))
        if t < cut:
            continue
        def n(k):
            v = num(o[k]) if o.get(k) else float("nan")
            return v if np.isfinite(v) else None
        b["series"].append([int(t), n("hs_m"), n("tp_s"), n("dir"), n("wind_kn"), n("wind_dir")])
    for b in out.values():
        b["series"].sort()
    return list(out.values())


# ---------------------------------------------------------------- main

def run(label, fn, *a):
    try:
        return fn(*a)
    except Exception as e:  # keep going: each source is independent
        log(label, "failed:", repr(e))
        if not label.endswith(" log"):     # the logs don't change anything on the page: nobody needs to see it there
            errors.append(f"{label}: {short(e)}")
        return None


KEEP_HOURS = 24   # how long data from an earlier run may stand in for a failed source


def load_previous():
    try:
        with open(os.path.join(DATA, "forecast.json"), encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return {}


def realign(seq, old_times, new_times):
    """Move an hourly series from the previous run's time axis onto this run's."""
    idx = {t: i for i, t in enumerate(old_times)}
    return [seq[idx[t]] if t in idx else None for t in new_times]


def spot_key(s):
    return s["name"], round(s["lat"], 3), round(s["lon"], 3)


def carry_models(snap, prev_snap, now_ms):
    """Models that failed this run keep their previous values (up to KEEP_HOURS old)."""
    if not prev_snap:
        return
    where = {spot_key(s): i for i, s in enumerate(prev_snap.get("spots", []))}
    was = [where.get(spot_key(s)) for s in snap["spots"]]   # a new or moved spot has no earlier values
    if all(i is None for i in was):
        return
    old_t, asof_prev = prev_snap.get("times", []), prev_snap.get("asof", {})
    kept = []
    for kind, models in (("wind", WIND_MODELS), ("wave", WAVE_MODELS)):
        have = snap[kind + "Models"]
        for m in models:
            if m in have or m not in prev_snap.get(kind + "Models", []):
                continue
            asof = asof_prev.get(m, prev_snap.get("generated", 0))
            if now_ms - asof > KEEP_HOURS * 3600e3:
                continue
            old = prev_snap[kind][m]
            blank = [[None] * len(snap["times"]) for _ in old[0]]
            snap[kind][m] = [blank if i is None else [realign(sr, old_t, snap["times"]) for sr in old[i]] for i in was]
            snap["asof"][m] = asof
            if m in prev_snap.get("labels", {}):
                snap["labels"][m] = prev_snap["labels"][m]
            kept.append(m)
        snap[kind + "Models"] = [m for m in models if m in snap[kind]]
    if snap.get("tide") is None and prev_snap.get("tide"):
        asof = asof_prev.get("tide", prev_snap.get("generated", 0))
        if now_ms - asof <= KEEP_HOURS * 3600e3:
            snap["tide"] = [[None] * len(snap["times"]) if i is None else realign(prev_snap["tide"][i], old_t, snap["times"]) for i in was]
            snap["asof"]["tide"] = asof
    if kept:
        log("kept from earlier runs:", kept)


def puertos_cached(spots, now, prev_extra):
    """The Puertos wave model only changes twice a day: download it only when there is a new run."""
    prev = (prev_extra or {}).get("wave")
    same_spots = (prev_extra or {}).get("spotNames") == [s["name"] for s in spots]
    usable = prev if prev and same_spots and now.timestamp() - prev.get("run", 0) < 36 * 3600 else None
    try:
        base = latest_wave_base(now)
    except Exception as e:
        if usable:
            errors.append(f"Puertos waves: {short(e)} (showing the earlier run)")
            return usable
        raise
    full = usable and all(len(x) == 12 for x in usable.get("spots", []))   # older copies only had the primary swell
    if full and usable.get("run") == int(base.timestamp()):
        log("Puertos wave run unchanged: reusing it")
        return usable
    try:
        return puertos_waves(spots, now, base)
    except Exception as e:
        if usable:
            errors.append(f"Puertos waves: {short(e)} (showing the earlier run)")
            return usable
        raise


def main():
    now = dt.datetime.now(UTC)
    now_ms = int(now.timestamp() * 1000)
    os.makedirs(os.path.join(DATA, "log"), exist_ok=True)
    prev = load_previous()

    spots = load_spots()
    names = [s["name"] for s in spots]
    run("sessions", copy_sessions)

    obs = (run("AEMET", aemet) or []) + (run("GRAFCAN", grafcan, now) or [])
    all_obs = run("observations log", save_observations, obs) or []
    stations = stations_from(all_obs)

    start = int(now.timestamp()) // 3600 * 3600 - 3 * 3600
    times = list(range(start, start + FORECAST_DAYS * 24 * 3600, 3600))
    # The page asks Open-Meteo itself (each visitor's own address). Here it is only needed for the
    # calibration log 3 times a day, plus a fallback copy for the page; GitHub's shared address often
    # hits Open-Meteo's daily limit, so ask as little as possible.
    due = log_due(now)
    have_prev = bool((prev.get("snap") or {}).get("windModels"))
    new_spots = {spot_key(s) for s in spots} != {spot_key(s) for s in (prev.get("snap") or {}).get("spots", [])}
    if (due and last_logged_run() < due.timestamp()) or not have_prev or new_spots:
        om, at_stations = open_meteo(spots, stations, times)
        run("forecast log", log_forecasts, at_stations, stations, times, now)
    else:
        om, at_stations = {}, {}
        log("Open-Meteo: not a log time, keeping the previous copy")

    extra = {"spotNames": names}
    extra["wave"] = run("Puertos waves", puertos_cached, spots, now, prev.get("extra"))
    tide = run("tide gauge", tide_gauge, now)
    if tide:
        run("tide gauge log", log_tide_gauge, tide)
    if tide is None:
        old = (prev.get("extra") or {}).get("tide")
        if old and old.get("series") and now.timestamp() - old["series"][-1][0] < KEEP_HOURS * 3600:
            tide = old
    extra["tide"] = tide
    extra["tides"] = run("official tides", official_tides, now)
    extra["ports"] = run("harbour tides", port_tides, now, sorted({s["port"] for s in spots} - {IHM_NAME})) or (prev.get("extra") or {}).get("ports") or {}
    run("buoys", fetch_buoys)
    extra["buoys"] = buoy_series()
    run("station check log", log_station_check, now, all_obs)
    run("wave forecast log", log_wave_forecasts, now)
    run("wave parts log", log_wave_parts, now, spots, om, times, extra["wave"])
    extra["waveLog"] = {"t": int(now.timestamp()), "msg": wave_log} if wave_log else (prev.get("extra") or {}).get("waveLog")
    harm = run("HARMONIE", harmonie, spots, now, prev.get("extra"))
    if harm is None:
        old = (prev.get("extra") or {}).get("harmonie")
        if old and (prev.get("extra") or {}).get("spotNames") == names and now.timestamp() - old.get("fetched", 0) < 24 * 3600:
            harm = old
    extra["harmonie"] = harm
    extra["laOliva"] = run("AEMET La Oliva", aemet_la_oliva) or (prev.get("extra") or {}).get("laOliva")

    snap = {"generated": now_ms, "times": times, "spots": spots,
            "labels": dict(WIND_MODELS, **WAVE_MODELS),
            "windModels": [], "waveModels": [], "wind": {}, "wave": {}, "tide": None, "asof": {}}
    labels = om.pop("labels", {})
    snap.update(om)
    snap["labels"].update(labels)
    for m in snap["windModels"] + snap["waveModels"]:
        snap["asof"][m] = now_ms
    if snap["tide"] is not None:
        snap["asof"]["tide"] = now_ms
    carry_models(snap, prev.get("snap"), now_ms)
    snap["errors"] = errors
    with open(os.path.join(DATA, "forecast.json"), "w", encoding="utf-8") as f:
        json.dump({"snap": snap, "obs": recent_obs(all_obs), "extra": extra}, f, separators=(",", ":"), allow_nan=False)
    log("wrote forecast.json; errors:", errors)


if __name__ == "__main__":
    main()
