"""Sats for Trash — stage 1 of automatic data: zaps straight from Nostr.

Reads the note ids from the Google Sheet (Notes and no_notes tabs), asks
several relays for the zap receipts (kind 9735) that point at those notes,
and writes:

  zaps.json     every zap found: id_note, npub, sats, zap_date, receipt id
  zappers.json  name / picture / nip05 / lud16 of every sender (kind 0)
  notes.json    stage 2: Bob's own outing notes read straight from Nostr
                (#Sats4Trash + "Outing #N"): date, bags, minutes, spot, photo
  data.json     everything the site shows, in one file (sheet + relays merged
                the same way the site does): outings, other notes, Trust Me
                Bro, zaps, Trash Miners, spots, totals. For bots, AIs and forks.
  report.md     sheet vs relays, note by note, so the two can be compared

The sheet always wins: the site only uses notes.json to fill empty cells and
to add outings that aren't in the sheet yet. Trust Me Bro payments stay manual.
"""
import asyncio, csv, io, json, os, re, sys, time, unicodedata
from datetime import datetime, timezone
from zoneinfo import ZoneInfo
import urllib.request
import urllib.parse
import concurrent.futures

import websockets  # pip install websockets

SHEET_ID = "1DRyYO2rM-hkRgXzJebkKYk5bj_BZaemFYZOU_7VnNJE"
# Relays where zap receipts usually land: the big general ones, the ones
# wallets publish to, and two that keep long history (nostr.band, primal).
RELAYS = [
    "wss://relay.damus.io",
    "wss://nos.lol",
    "wss://relay.primal.net",
    "wss://relay.nostr.band",
    "wss://relay.snort.social",
    "wss://nostr.mom",
    "wss://offchain.pub",
    "wss://relay.nostr.net",
    "wss://nostr.wine",
]
# Primal's caching service: what the Primal app itself reads. It indexes zaps
# from many relays and keeps old ones, which is why Primal shows zaps that
# other apps miss. It isn't a plain relay; it takes "cache" requests.
PRIMAL_CACHE = "wss://cache2.primal.net/v1"
OUT_DIR = os.environ.get("S4T_DATA_DIR", "data")
# Signers a Lightning server has used besides the key its address reports
# today. Primal signed with f8161136… until Dec 2026 and f819a638… after
# (checked: every zap on the outings from 12/12 matches the sheet).
EXTRA_SIGNERS = {
    "f819a63879ab06d51eafe069a0417f49ef58b374254011ad7b5cadc1159fa63d": "Primal (from Dec 2026)",
    "f81611363554b64306467234d7396ec88455707633f54738f6c4683535098cd3": "Primal (until Dec 2026)",
}
TZ = ZoneInfo("Atlantic/Canary")
CHUNK = 50           # note ids per REQ (small, so relays don't cut the answer)
LIMIT = 5000         # ask for everything, not the relay's default page
RELAY_TIMEOUT = 25   # seconds per request

# ── bech32 (npub / note / nevent) ──────────────────────────────────────────
CHARSET = "qpzry9x8gf2tvdw0s3jn54khce6mua7l"

def _polymod(values):
    gen = [0x3b6a57b2, 0x26508e6d, 0x1ea119fa, 0x3d4233dd, 0x2a1462b3]
    chk = 1
    for v in values:
        b = chk >> 25
        chk = (chk & 0x1ffffff) << 5 ^ v
        for i in range(5):
            chk ^= gen[i] if ((b >> i) & 1) else 0
    return chk

def _hrp_expand(hrp):
    return [ord(x) >> 5 for x in hrp] + [0] + [ord(x) & 31 for x in hrp]

def _convertbits(data, frombits, tobits, pad=True):
    acc, bits, ret, maxv = 0, 0, [], (1 << tobits) - 1
    for value in data:
        acc = (acc << frombits) | value
        bits += frombits
        while bits >= tobits:
            bits -= tobits
            ret.append((acc >> bits) & maxv)
    if pad and bits:
        ret.append((acc << (tobits - bits)) & maxv)
    return ret

def bech32_encode(hrp, data8):
    data = _convertbits(data8, 8, 5)
    values = _hrp_expand(hrp) + data
    polymod = _polymod(values + [0] * 6) ^ 1
    checksum = [(polymod >> 5 * (5 - i)) & 31 for i in range(6)]
    return hrp + "1" + "".join(CHARSET[d] for d in data + checksum)

def bech32_decode(s):
    s = s.lower()
    pos = s.rfind("1")
    hrp, data = s[:pos], [CHARSET.find(c) for c in s[pos + 1:]]
    if -1 in data or _polymod(_hrp_expand(hrp) + data) != 1:
        raise ValueError("bad bech32")
    return hrp, bytes(_convertbits(data[:-6], 5, 8, False))

def to_npub(hex_pubkey):
    return bech32_encode("npub", bytes.fromhex(hex_pubkey))

def event_id_hex(value):
    """Accepts a 64-char hex id, note1… or nevent1… and returns hex (or None)."""
    v = (value or "").strip()
    if v.startswith("nostr:"):
        v = v[6:]
    if re.fullmatch(r"[0-9a-fA-F]{64}", v):
        return v.lower()
    try:
        hrp, data = bech32_decode(v)
    except Exception:
        return None
    if hrp == "note" and len(data) == 32:
        return data.hex()
    if hrp == "nevent":           # TLV: type 0 = 32-byte event id
        i = 0
        while i + 2 <= len(data):
            t, l = data[i], data[i + 1]
            if t == 0 and l == 32:
                return data[i + 2:i + 34].hex()
            i += 2 + l
    return None

# ── zap receipt parsing (NIP-57) ───────────────────────────────────────────
BOLT11_MULT = {"m": 10**-3, "u": 10**-6, "n": 10**-9, "p": 10**-12}

def bolt11_sats(invoice):
    m = re.match(r"^ln(?:bc|tb|bcrt)(\d+)([munp]?)1", (invoice or "").lower())
    if not m:
        return None
    amount = int(m.group(1)) * BOLT11_MULT.get(m.group(2), 1)
    return int(round(amount * 100_000_000))

def tag(ev, name):
    for t in ev.get("tags", []):
        if len(t) >= 2 and t[0] == name:
            return t[1]
    return None

def parse_receipt(ev):
    """Returns dict or None. Amount from the paid invoice (what actually moved)."""
    note = tag(ev, "e")
    bolt11 = tag(ev, "bolt11")
    sats = bolt11_sats(bolt11)
    sender = tag(ev, "P")
    desc = tag(ev, "description")
    if desc:
        try:
            req = json.loads(desc)
            sender = sender or req.get("pubkey")
            if sats is None:
                amt = tag(req, "amount")
                sats = int(amt) // 1000 if amt else None
        except Exception:
            pass
    if not note or not sats or not sender or not re.fullmatch(r"[0-9a-f]{64}", sender):
        return None
    when = datetime.fromtimestamp(ev["created_at"], tz=timezone.utc).astimezone(TZ)
    return {
        "note_event": note,
        "npub": to_npub(sender),
        "sats": sats,
        "zap_date": when.strftime("%Y-%m-%d"),
        "receipt": ev["id"],
        "bolt11": bolt11,
        "receipt_pubkey": ev.get("pubkey"),
    }

# ── relays ─────────────────────────────────────────────────────────────────
async def query(relay, flt):
    events = []
    try:
        async with websockets.connect(relay, open_timeout=10, max_size=2**23) as ws:
            sub = "s4t%d" % int(time.time() * 1000)
            await ws.send(json.dumps(["REQ", sub, flt]))
            async def read():
                while True:
                    msg = json.loads(await ws.recv())
                    if msg[0] == "EVENT" and msg[1] == sub:
                        events.append(msg[2])
                    elif msg[0] in ("EOSE", "CLOSED") and msg[1] == sub:
                        return
            await asyncio.wait_for(read(), RELAY_TIMEOUT)
            await ws.send(json.dumps(["CLOSE", sub]))
    except Exception as e:
        print(f"  ! {relay}: {type(e).__name__} {e}", file=sys.stderr)
    return events

SOURCES = {}   # receipt id -> set of sources that returned it (for the report)

async def query_all(flt_list, track=False):
    """Runs every filter on every relay; returns unique events by id."""
    seen = {}
    jobs = [(r, f) for r in RELAYS for f in flt_list]
    results = await asyncio.gather(*[query(r, f) for r, f in jobs])
    for (relay, _), evs in zip(jobs, results):
        for ev in evs:
            seen[ev["id"]] = ev
            if track:
                SOURCES.setdefault(ev["id"], set()).add(relay.replace("wss://", ""))
    return list(seen.values())

CACHE_ASKED = {}   # receipt id → note we asked Primal about
CACHE_KINDS = {}   # note → {kind: count} of non-receipt events Primal returned

async def primal_cache_zaps(hexes):
    """Zap receipts per note from Primal's cache (one request per note)."""
    found = {}
    CACHE_ASKED.clear()
    try:
        async with websockets.connect(PRIMAL_CACHE, open_timeout=15, max_size=2**24) as ws:
            for n, h in enumerate(hexes):
                for req in (["event_zaps_by_satszapped", {"event_id": h, "limit": 500}],
                            ["event_actions", {"event_id": h, "kind": 9735, "limit": 500}]):
                    sub = f"pc{n}{req[0][:6]}"
                    await ws.send(json.dumps(["REQ", sub, {"cache": req}]))
                    async def read():
                        while True:
                            msg = json.loads(await ws.recv())
                            if msg[0] == "EVENT" and msg[1] == sub:
                                k = msg[2].get("kind")
                                if k == 9735:
                                    found[msg[2]["id"]] = msg[2]
                                    CACHE_ASKED[msg[2]["id"]] = h
                                else:
                                    CACHE_KINDS.setdefault(h, {})
                                    CACHE_KINDS[h][k] = CACHE_KINDS[h].get(k, 0) + 1
                            elif msg[0] in ("EOSE", "CLOSED", "NOTICE") and (len(msg) < 2 or msg[1] == sub or msg[0] == "NOTICE"):
                                return
                    try:
                        await asyncio.wait_for(read(), 15)
                    except asyncio.TimeoutError:
                        print(f"  ! primal cache timeout on {h[:8]} {req[0]}", file=sys.stderr)
    except Exception as e:
        print(f"  ! primal cache: {type(e).__name__} {e}", file=sys.stderr)
    for rid in found:
        SOURCES.setdefault(rid, set()).add("primal-cache")
    return list(found.values())

# ── stage 2: Bob's outing notes ────────────────────────────────────────────
# Notes by this Trash Miner (found in the outers tab by Lightning address)
# are read automatically. Other Trash Miners stay 100% manual in the sheet.
AUTO_MINER_LN = "bitcoinkook@primal.net"

def auto_miner():
    """(id_outer, pubkey hex) of the Trash Miner whose notes are automatic."""
    rows = sheet("outers")
    head = [h.strip().lower() for h in rows[0]] if rows else []
    ln = next((i for i, h in enumerate(head) if "ln" in h and "address" in h), None)
    npc = next((i for i, h in enumerate(head) if "npub" in h), None)
    for r in rows[1:]:
        if ln is not None and npc is not None and len(r) > max(ln, npc) \
                and r[ln].strip().lower() == AUTO_MINER_LN:
            hrp, data = bech32_decode(r[npc].strip())
            if hrp == "npub":
                return r[0].strip(), data.hex()
    return None, None

def plain(text):
    """Lowercase, no accents, letters and digits only (for spot matching)."""
    t = unicodedata.normalize("NFKD", text or "")
    return re.sub(r"[^a-z0-9]", "", "".join(c for c in t if not unicodedata.combining(c)).lower())

def line_with(content, marker):
    for ln in content.splitlines():
        if marker in ln:
            return ln
    return ""

def parse_outing(ev, spots, outer_id):
    """Reads an outing note. Returns dict, or None if it isn't one."""
    c = ev.get("content", "")
    tagged = any(len(t) > 1 and t[0] == "t" and t[1].lower() == "sats4trash" for t in ev.get("tags", []))
    if "#sats4trash" not in c.lower() and not tagged:
        return None
    m = re.search(r"outing\s*#\s*(\d+)", c, re.I)
    if not m:
        return None
    n = read_fields(ev, spots, outer_id)
    n["id"] = m.group(1)
    return n

def read_fields(ev, spots, outer_id):
    """Date, minutes, bags, spot and photo of an outing note (no id)."""
    c = ev.get("content", "")
    problems = []
    # ⏱️ ~15 minutes · ~1h 20 min · 45'
    t = line_with(c, "⏱")
    h = re.search(r"(\d+(?:[.,]\d+)?)\s*h", t, re.I)
    mm = re.search(r"(\d+)\s*(?:min|m\b|')", t, re.I)
    minutes = (round(float(h.group(1).replace(",", ".")) * 60) if h else 0) + (int(mm.group(1)) if mm else 0)
    if not minutes:
        n = re.search(r"(\d+)", t)
        minutes = int(n.group(1)) if n else 0
    if not minutes:
        problems.append("no minutes (⏱️ line)")
    # 💰 1 bag of trash · 1,5 bags · ½ bag
    b = line_with(c, "💰")
    bm = re.search(r"(\d+(?:[.,]\d+)?|½)\s*bags?", b, re.I)
    bags = (0.5 if bm.group(1) == "½" else float(bm.group(1).replace(",", "."))) if bm else 0
    if not bags:
        problems.append("no bags (💰 line)")
    # 📍 Corralejo, Centro de Salud. → longest spot name found in the line
    place = line_with(c, "📍")
    pp = plain(place)
    hits = [(len(plain(name)), sid) for sid, name in spots if plain(name) and plain(name) in pp]
    spot = max(hits)[1] if hits else ""
    if not spot:
        problems.append(f"no spot match: {place.strip() or '(no 📍 line)'}")
    # Photo: the second image, or the first if there's only one
    imgs = re.findall(r"https?://\S+?\.(?:jpe?g|png|webp|gif|heic)(?:\?\S*)?(?=\s|$)", c, re.I)
    image = imgs[1] if len(imgs) > 1 else (imgs[0] if imgs else "")
    if not image:
        problems.append("no photo")
    when = datetime.fromtimestamp(ev["created_at"], tz=timezone.utc).astimezone(TZ)
    return {
        "date": when.strftime("%Y-%m-%d"),
        "event_id": bech32_encode("note", bytes.fromhex(ev["id"])),
        "event_hex": ev["id"],
        "created_at": ev["created_at"],
        "bags": bags,
        "image_url": image,
        "spot_id": spot,
        "id_outer": outer_id,
        "minutes": minutes,
        "problems": problems,
    }

async def auto_notes(prev_notes, sheet_events=None):
    """Bob's outing notes from relays, merged with the ones found before.
    Returns ({id: note}, info lines for the report, {event_hex: other-stuff note}).
    Other-stuff notes: #Sats4Trash but no "Outing #N" (replies included)."""
    info = []
    try:
        outer_id, pk = auto_miner()
    except Exception as e:
        return prev_notes, [f"could not read outers: {e}"], {}
    if not pk:
        return prev_notes, [f"no npub found in outers for {AUTO_MINER_LN}"], {}
    try:
        spots = [(r[0].strip(), r[1].strip()) for r in sheet("Spots")[1:] if len(r) > 1 and r[0].strip()]
    except Exception as e:
        spots = []
        info.append(f"could not read Spots: {e}")
    flts = [{"kinds": [1], "authors": [pk], "#t": ["sats4trash", "Sats4Trash", "SATS4TRASH"], "limit": 1000},
            {"kinds": [1], "authors": [pk], "limit": 300}]          # in case a note has no t tag
    notes = dict(prev_notes)
    dupes = []
    others = {}
    for ev in await query_all(flts):
        if ev.get("pubkey") != pk:
            continue
        n = parse_outing(ev, spots, outer_id)
        if not n:
            o = parse_other(ev, outer_id)
            if o:
                others[o["event_hex"]] = o
            continue
        old = notes.get(n["id"])
        if old and old["event_hex"] != n["event_hex"]:
            dupes.append(n["id"])
            # Same number on two notes: the one in the sheet wins, else the first posted.
            want = (sheet_events or {}).get(n["id"])
            if want:
                if old["event_hex"] == want or n["event_hex"] != want:
                    continue
            elif old["created_at"] <= n["created_at"]:
                continue
        notes[n["id"]] = n
    if dupes:
        info.append("outing numbers on more than one note (the sheet's note kept, else the first): "
                    + ", ".join(sorted(set(dupes), key=int)))
    return notes, info, others

def parse_other(ev, outer_id):
    """An other-stuff note: #Sats4Trash and no "Outing #N" (replies count too). Else None."""
    c = ev.get("content", "")
    tags = ev.get("tags", [])
    tagged = any(len(t) > 1 and t[0] == "t" and t[1].lower() == "sats4trash" for t in tags)
    if "#sats4trash" not in c.lower() and not tagged:
        return None
    if re.search(r"outing\s*#\s*\d+", c, re.I):
        return None
    when = datetime.fromtimestamp(ev["created_at"], tz=timezone.utc).astimezone(TZ)
    return {"event_hex": ev["id"], "event_id": bech32_encode("note", bytes.fromhex(ev["id"])),
            "date": when.strftime("%Y-%m-%d"), "created_at": ev["created_at"], "id_outer": outer_id}

# ── stage 3: other Trash Miners (ready, switched off) ──────────────────────
# Notes by other Trash Miners are logged automatically only if:
#   1. their outer id is listed in AUTO_OTHER_MINERS (Bob turns them on one by one),
#   2. the note has #Sats4Trash and mentions Bob (@bitcoinkook),
#   3. Bob has reacted to the note with a shaka 🤙 from his own account.
# With a 💰 line it's an outing (gets the project's next outing number, in
# posting order); without, it's an other-stuff note (shown once zapped).
# Notes waiting for Bob's 🤙 are listed in the report only.
AUTO_OTHER_MINERS = []          # outer ids from the outers tab, e.g. ["2", "3"]
APPROVAL_EMOJI = "🤙"

def other_miners():
    """{pubkey hex: outer id} for every Trash Miner in the outers tab."""
    rows = sheet("outers")
    head = [h.strip().lower() for h in rows[0]] if rows else []
    npc = next((i for i, h in enumerate(head) if "npub" in h), None)
    res = {}
    for r in rows[1:]:
        if npc is not None and len(r) > npc and r[0].strip():
            hrp, data = bech32_decode(r[npc].strip())
            if hrp == "npub":
                res[data.hex()] = r[0].strip()
    return res

def mentions(ev, pk):
    if any(len(t) > 1 and t[0] == "p" and t[1] == pk for t in ev.get("tags", [])):
        return True
    return to_npub(pk) in ev.get("content", "")

async def miners_notes(prev, bob_pk, spots):
    """Other Trash Miners' candidate notes, with Bob's approval state.
    Returns ({event_hex: note}, info lines)."""
    info = []
    if not AUTO_OTHER_MINERS:
        return prev, ["switched off (no Trash Miner listed in AUTO_OTHER_MINERS)"]
    miners = {pk: oid for pk, oid in other_miners().items() if oid in AUTO_OTHER_MINERS and pk != bob_pk}
    if not miners:
        return prev, ["no npub in outers for the listed Trash Miners"]
    found = dict(prev)
    authors = list(miners)
    flts = [{"kinds": [1], "authors": authors, "#t": ["sats4trash", "Sats4Trash", "SATS4TRASH"], "limit": 1000},
            {"kinds": [1], "authors": authors, "#p": [bob_pk], "limit": 1000}]
    for ev in await query_all(flts):
        oid = miners.get(ev.get("pubkey"))
        if not oid or ev["id"] in found:
            continue
        c = ev.get("content", "")
        tagged = any(len(t) > 1 and t[0] == "t" and t[1].lower() == "sats4trash" for t in ev.get("tags", []))
        if not (tagged or "#sats4trash" in c.lower()) or not mentions(ev, bob_pk):
            continue
        n = read_fields(ev, spots, oid)
        n["kind"] = "outing" if line_with(c, "💰") else "other"
        n["approved"] = False
        found[ev["id"]] = n
    # Bob's approvals: a 🤙 reaction signed by Bob on the note.
    waiting = [h for h, n in found.items() if not n.get("approved")]
    for i in range(0, len(waiting), CHUNK):
        for r in await query_all([{"kinds": [7], "authors": [bob_pk], "#e": waiting[i:i + CHUNK]}]):
            if r.get("pubkey") == bob_pk and r.get("content", "").startswith(APPROVAL_EMOJI):
                for t in r.get("tags", []):
                    if len(t) > 1 and t[0] == "e" and t[1] in found:
                        found[t[1]]["approved"] = True
    return found, info

# ── data.json: the site's data in one file ────────────────────────────────
def norm_date(v):
    t = str(v or "").strip()
    m = re.fullmatch(r"(\d{4})-(\d{1,2})-(\d{1,2})", t)
    if m:
        return f"{m[1]}-{int(m[2]):02d}-{int(m[3]):02d}"
    m = re.fullmatch(r"(\d{1,2})/(\d{1,2})/(\d{4})", t)
    if m:
        return f"{m[3]}-{int(m[2]):02d}-{int(m[1]):02d}"
    return t

def num(v, kind=float):
    try:
        return kind(float(str(v or "").replace(",", ".").strip() or 0))
    except ValueError:
        return kind(0)

def is_tmb(i):
    return bool(re.fullmatch(r"tmb\d+", i, re.I)) or (i.isdigit() and int(i) > 100000)

def note_link(ev):
    ev = (ev or "").strip()
    return f"https://njump.me/{ev}" if ev else ""

def build_data(now, zaps, zappers, outings, others):
    """Same merge as the site: relays rule for zaps (sheet-only zaps kept, one
    per account per note), the sheet rules for notes (notes from Nostr fill gaps)."""
    rows = {t: sheet(t) for t in ("Notes", "no_notes", "tmb_notes", "Zaps", "Spots", "outers")}
    spots = {r[0].strip(): r[1].strip() for r in rows["Spots"][1:] if len(r) > 1 and r[0].strip()}
    miners = {}
    for r in rows["outers"][1:]:
        if r and r[0].strip():
            miners[r[0].strip()] = {"id": r[0].strip(), "name": (r[1] if len(r) > 1 else "").strip(),
                                    "npub": (r[2] if len(r) > 2 else "").strip()}
    def zapper_name(npub):
        return (zappers.get(npub) or {}).get("display_name", "")
    # zaps per note
    sheet_z = {}
    for r in rows["Zaps"][1:]:
        if len(r) > 2 and r[0].strip():
            sheet_z.setdefault(r[0].strip(), []).append(
                {"npub": r[1].strip(), "sats": num(r[2], int), "date": norm_date(r[3] if len(r) > 3 else "")})
    relay_z = {}
    for z in zaps:
        if z.get("id_note") and not str(z["id_note"]).startswith("c:"):
            relay_z.setdefault(z["id_note"], []).append({"npub": z["npub"], "sats": z["sats"], "date": z["zap_date"]})
    def collapse(lst):
        out, by = [], {}
        for z in lst:
            if not z["npub"]:
                out.append(dict(z)); continue
            m = by.get(z["npub"])
            if m:
                m["sats"] += z["sats"]
                if z["date"] and (not m["date"] or z["date"] < m["date"]):
                    m["date"] = z["date"]
            else:
                by[z["npub"]] = dict(z); out.append(by[z["npub"]])
        return out
    def zaps_for(i):
        if is_tmb(i):
            lst = [dict(z) for z in sheet_z.get(i, [])]
        else:
            rel = collapse(relay_z.get(i, []))
            seen = {z["npub"] for z in rel}
            lst = collapse(rel + [z for z in sheet_z.get(i, []) if not z["npub"] or z["npub"] not in seen])
        for z in lst:
            z["name"] = zapper_name(z["npub"])
        return sorted(lst, key=lambda z: -z["sats"])
    # outings: sheet first, notes from Nostr fill empty cells or add rows
    out = {}
    for r in rows["Notes"][1:]:
        r = (r + [""] * 8)[:8]
        if r[0].strip():
            out[r[0].strip()] = [c.strip() for c in r]
    for n in outings.values():
        vals = [n["id"], n["date"], n["event_id"], f"{n['bags']:g}" if n["bags"] else "", n["image_url"],
                n["spot_id"], n["id_outer"], str(n["minutes"]) if n["minutes"] else ""]
        row = out.setdefault(n["id"], vals)
        for k, v in enumerate(vals):
            if v and not row[k]:
                row[k] = v
    outing_list = []
    for i, r in sorted(out.items(), key=lambda kv: num(kv[0], int)):
        if not (r[1] and r[2]):
            continue
        zz = zaps_for(i)
        outing_list.append({
            "id": i, "date": norm_date(r[1]), "note": note_link(r[2]),
            "trash_miner": r[6], "trash_miner_name": (miners.get(r[6]) or {}).get("name", ""),
            "spot": r[5], "spot_name": spots.get(r[5], ""),
            "bags": num(r[3]), "minutes": num(r[7], int), "photo": r[4],
            "sats": sum(z["sats"] for z in zz), "zaps": zz})
    def simple(rowset, extra=()):
        res = []
        head = [h.strip().lower() for h in (rowset[0] if rowset else [])]
        oi = next((k for k, h in enumerate(head) if "outer" in h), None)
        for r in rowset[1:]:
            if not r or not r[0].strip():
                continue
            i = r[0].strip()
            zz = zaps_for(i)
            res.append({"id": i, "date": norm_date(r[1] if len(r) > 1 else ""),
                        "note": note_link(r[2] if len(r) > 2 else ""),
                        "trash_miner": (r[oi].strip() if oi is not None and len(r) > oi else ""),
                        "sats": sum(z["sats"] for z in zz), "zaps": zz})
        have = {x["id"] for x in res}
        for o in extra:
            if o.get("id") and o["id"] not in have:
                zz = zaps_for(o["id"])
                res.append({"id": o["id"], "date": o["date"], "note": note_link(o["event_id"]),
                            "trash_miner": o.get("id_outer", ""), "sats": sum(z["sats"] for z in zz), "zaps": zz})
        return sorted(res, key=lambda x: num(re.sub(r"\D", "", x["id"]), int))
    other_list = simple(rows["no_notes"], others.values())
    tmb_list = simple(rows["tmb_notes"])
    everything = outing_list + other_list + tmb_list
    data = {
        "generated": now,
        "about": "Sats for Trash (satsfortrash.com): beach and street cleanups posted on Nostr and "
                 "rewarded with zaps. Zaps are counted one per account per note; self-zaps don't count. "
                 "Other-stuff and Trust Me Bro ids are shown on the site minus 9000 and 100000.",
        "totals": {"outings": len(outing_list), "bags": round(sum(o["bags"] for o in outing_list), 2),
                   "minutes": sum(o["minutes"] for o in outing_list),
                   "sats": sum(x["sats"] for x in everything),
                   "zaps": sum(len(x["zaps"]) for x in everything)},
        "trash_miners": list(miners.values()),
        "spots": [{"id": k, "name": v} for k, v in spots.items()],
        "outings": outing_list, "other_notes": other_list, "trust_me_bro": tmb_list,
    }
    with open(os.path.join(OUT_DIR, "data.json"), "w") as f:
        json.dump(data, f, indent=1, ensure_ascii=False)
    return data["totals"]

# ── NIP-05 check ─────────────────────────────────────────────────────────
def nip05_ok(nip05, pubkey_hex):
    """True if name@domain/.well-known/nostr.json maps that name to this pubkey."""
    try:
        name, domain = nip05.strip().lower().split("@", 1)
        if not name or not re.fullmatch(r"[a-z0-9.-]+", domain):
            return False
        url = f"https://{domain}/.well-known/nostr.json?name={urllib.parse.quote(name)}"
        req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (sats4trash zap checker)"})
        with urllib.request.urlopen(req, timeout=10) as r:
            names = json.loads(r.read().decode("utf-8")).get("names", {})
        return str(names.get(name, "")).lower() == pubkey_hex.lower()
    except Exception:
        return False

# ── sheet ──────────────────────────────────────────────────────────────────
def sheet(name):
    url = f"https://docs.google.com/spreadsheets/d/{SHEET_ID}/gviz/tq?tqx=out:csv&sheet={name}"
    with urllib.request.urlopen(url, timeout=60) as r:
        rows = list(csv.reader(io.StringIO(r.read().decode("utf-8"))))
    return rows

def note_ids():
    """{event_hex: sheet id} from Notes (col C) and no_notes (col C)."""
    out = {}
    for tab in ("Notes", "no_notes"):
        try:
            rows = sheet(tab)
        except Exception as e:
            print(f"! could not read {tab}: {e}", file=sys.stderr)
            if tab == "Notes":
                raise
            continue
        for r in rows[1:]:
            if len(r) > 2 and r[0].strip():
                h = event_id_hex(r[2])
                if h:
                    out[h] = r[0].strip()
                else:
                    print(f"  ? {tab} id {r[0]}: event_id not readable: {r[2][:20]}", file=sys.stderr)
    return out

def sheet_zaps():
    """{id_note: [(npub, sats), ...]} from the Zaps tab."""
    out = {}
    for r in sheet("Zaps")[1:]:
        if len(r) > 2 and r[0].strip():
            try:
                sats = int(float(r[2] or 0))
            except ValueError:
                continue
            out.setdefault(r[0].strip(), []).append(((r[1] or "").strip(), sats))
    return out

def sheet_names():
    """npub → display name from the Zappers tab (for the report)."""
    names = {}
    try:
        for r in sheet("Zappers")[1:]:
            if len(r) > 1 and r[0].strip():
                names[r[0].strip()] = r[1].strip()
    except Exception:
        pass
    return names

def trusted_signers():
    """Keys allowed to sign zap receipts: the nostrPubkey that each Trash
    Miner's Lightning address publishes (LNURL, NIP-57). Apps like Primal and
    Amethyst check the same thing. Returns (set, notes for the report)."""
    keys, notes = set(), []
    try:
        rows = sheet("outers")
    except Exception as e:
        return keys, [f"could not read outers: {e}"]
    head = [h.strip().lower() for h in rows[0]] if rows else []
    col = next((i for i, h in enumerate(head) if "ln" in h and "address" in h), None)
    if col is None:
        return keys, ["outers tab has no ln_address column"]
    for r in rows[1:]:
        addr = (r[col] if len(r) > col else "").strip()
        if "@" not in addr:
            continue
        user, domain = addr.split("@", 1)
        url = f"https://{domain}/.well-known/lnurlp/{user}"
        try:
            # Some servers (Primal) refuse requests without a browser-like User-Agent
            req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (sats-for-trash zap fetcher)",
                                                        "Accept": "application/json"})
            with urllib.request.urlopen(req, timeout=20) as resp:
                info = json.loads(resp.read().decode("utf-8"))
            pk = (info.get("nostrPubkey") or "").lower()
            if re.fullmatch(r"[0-9a-f]{64}", pk):
                keys.add(pk)
                notes.append(f"{addr} → {pk[:8]}…")
            else:
                notes.append(f"{addr}: no nostrPubkey (can't receive zaps)")
        except Exception as e:
            notes.append(f"{addr}: lookup failed ({type(e).__name__} {getattr(e, 'code', '')})")
            # Don't filter on a partial list: a Trash Miner's real zaps
            # would be thrown out (and forgotten) because of one bad lookup.
            return set(), notes + ["a lookup failed: receipts are NOT filtered this run"]
    for k, label in EXTRA_SIGNERS.items():
        if k not in keys:
            keys.add(k)
            notes.append(f"extra: {label} → {k[:8]}…")
    return keys, notes

# ── main ───────────────────────────────────────────────────────────────────
async def main():
    os.makedirs(OUT_DIR, exist_ok=True)
    ids = note_ids()
    print(f"{len(ids)} notes in the sheet")

    # Stage 2: Bob's own outing notes. Outings not in the sheet yet are added
    # to the zap search too.
    prev_notes, prev_others, prev_file = {}, {}, {}
    notes_path = os.path.join(OUT_DIR, "notes.json")
    if os.path.exists(notes_path):
        with open(notes_path) as f:
            prev_file = json.load(f)
        miner_hexes = {m["event_hex"] for m in prev_file.get("miners", [])}
        prev_notes = {n["id"]: n for n in prev_file.get("notes", []) if n["event_hex"] not in miner_hexes}
        prev_others = {o["event_hex"]: o for o in prev_file.get("others", [])}
    outings, notes_info, found_others = await auto_notes(prev_notes, {v: k for k, v in ids.items()})
    sheet_ids = set(ids.values())

    # Stage 3: other Trash Miners' notes (need Bob's 🤙). Approved outings get
    # the next free outing number; a number later taken by the sheet or by one
    # of Bob's own "Outing #N" notes makes theirs move up to the next free one.
    prev_miners = {m["event_hex"]: m for m in prev_file.get("miners", [])}
    try:
        bob_oid, bob_pk = auto_miner()
        spots_now = [(r[0].strip(), r[1].strip()) for r in sheet("Spots")[1:] if len(r) > 1 and r[0].strip()]
        miners, miners_info = await miners_notes(prev_miners, bob_pk, spots_now) if bob_pk else (prev_miners, [])
    except Exception as e:
        miners, miners_info = prev_miners, [f"could not check other Trash Miners: {e}"]
    miners = {h: m for h, m in miners.items() if h not in ids}          # the sheet already has it
    bob_ids = {n["id"] for n in outings.values() if n["event_hex"] not in miners}
    used = {i for i in sheet_ids if str(i).isdigit() and int(i) < 9000} | {n["id"] for n in outings.values()}
    for m in miners.values():
        if m["kind"] == "outing" and m.get("id") and (m["id"] in sheet_ids or m["id"] in bob_ids):
            del m["id"]
    used |= {m["id"] for m in miners.values() if m.get("id")}
    nxt = max([int(i) for i in used if str(i).isdigit()] + [0]) + 1
    for m in sorted(miners.values(), key=lambda m: m["created_at"]):
        if m["kind"] == "outing" and m["approved"]:
            if not m.get("id"):
                m["id"] = str(nxt)
                nxt += 1
            outings[m["id"]] = dict(m)
        elif m["kind"] == "other" and m["approved"]:
            found_others.setdefault(m["event_hex"], {k: m[k] for k in ("event_hex", "event_id", "date", "created_at", "id_outer")})

    # Other-stuff notes: remembered, dropped if the sheet already has them, and
    # numbered (after the last no_notes id) only once they get a zap. Until
    # then they carry a temporary id so their zaps are still collected.
    others = dict(prev_others)
    for h, o in found_others.items():
        others.setdefault(h, o)
    others = {h: o for h, o in others.items() if h not in ids}
    for o in others.values():
        if o.get("id") in sheet_ids:
            del o["id"]                      # number taken by a row added by hand: renumber
    for h, o in others.items():
        ids[h] = o.get("id") or "c:" + h[:16]
    new_outings = sorted((n for n in outings.values() if n["id"] not in sheet_ids), key=lambda n: int(n["id"]))
    for n in new_outings:
        ids[n["event_hex"]] = n["id"]
    print(f"{len(outings)} outing notes found, {len(new_outings)} not in the sheet yet")
    hexes = list(ids)
    filters = [{"kinds": [9735], "#e": hexes[i:i + CHUNK], "limit": LIMIT} for i in range(0, len(hexes), CHUNK)]
    relay_receipts = await query_all(filters, track=True)
    cache_receipts = await primal_cache_zaps(hexes)
    merged = {ev["id"]: ev for ev in relay_receipts + cache_receipts}
    receipts = list(merged.values())
    print(f"{len(relay_receipts)} receipts from relays, {len(cache_receipts)} from Primal cache, {len(receipts)} unique")

    # Memory: start from every zap found in earlier runs, so a zap that a
    # relay later forgets stays in our file. New receipts are only added.
    zaps, seen_invoices, seen_receipts = [], set(), set()
    prev_path = os.path.join(OUT_DIR, "zaps.json")
    note_authors = {}
    if os.path.exists(prev_path):
        with open(prev_path) as f:
            prev_file = json.load(f)
        note_authors = prev_file.get("note_authors", {})
        # Rejected receipts are kept too and checked again each run, so a
        # wrong signer list can never make us forget a real zap.
        prev = prev_file.get("zaps", []) + prev_file.get("rejected", [])
        # Zaps recovered by hand (e.g. lost while a signer was wrongly rejected).
        rec_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "recovered.json")
        if os.path.exists(rec_path):
            with open(rec_path) as f:
                known = {z["receipt"] for z in prev}
                prev += [z for z in json.load(f).get("zaps", []) if z["receipt"] not in known]
        for z in prev:
            if z.get("note_event") and z["note_event"] in ids:
                z["id_note"] = ids[z["note_event"]]      # follow sheet id changes
            elif z.get("id_note") not in ids.values():
                continue                                  # note no longer in the sheet
            zaps.append(z)
            seen_receipts.add(z["receipt"])
            if z.get("bolt11"):
                seen_invoices.add(z["bolt11"])
        print(f"{len(zaps)} zaps remembered from earlier runs")
    signers, signer_notes = trusted_signers()
    rejected = []
    if signers:
        kept = []
        for z in zaps:
            if z.get("receipt_pubkey") in signers:
                kept.append(z)
            else:
                z["reason"] = "wrong signer"
                rejected.append(z)
        zaps = kept
    else:
        print("! no trusted signers found: receipts are not filtered this run", file=sys.stderr)
    remembered = len(zaps)
    today = datetime.now(TZ).strftime("%Y-%m-%d")
    unmatched = []   # receipts Primal gave for one of our notes that point elsewhere
    for ev in receipts:
        z = parse_receipt(ev)
        if not z or z["note_event"] not in ids:
            asked = CACHE_ASKED.get(ev.get("id"))
            if asked in ids:
                unmatched.append((ids[asked], z, ev))
            continue
        if z["receipt"] in seen_receipts or (z["bolt11"] and z["bolt11"] in seen_invoices):
            continue                    # already have it (or same payment published twice)
        if signers and z["receipt_pubkey"] not in signers:
            z["reason"] = "wrong signer"
            rejected.append(z)          # not signed by the Trash Miner's Lightning server
            seen_receipts.add(z["receipt"])
            continue
        seen_receipts.add(z["receipt"])
        if z["bolt11"]:
            seen_invoices.add(z["bolt11"])
        z["id_note"] = ids[z["note_event"]]
        z["first_seen"] = today
        zaps.append(z)
    print(f"{len(zaps) - remembered} new zaps this run")

    # Self-zaps: a Trash Miner zapping their own note doesn't count.
    # Note authors are looked up once and remembered.
    missing = [h for h in ids if h not in note_authors]
    if missing:
        flts = [{"ids": missing[i:i + CHUNK]} for i in range(0, len(missing), CHUNK)]
        for ev in await query_all(flts):
            if ev.get("id") in ids and re.fullmatch(r"[0-9a-f]{64}", ev.get("pubkey", "")):
                note_authors[ev["id"]] = ev["pubkey"]
        print(f"note authors: asked {len(missing)}, know {len(note_authors)}")
    event_by_id = {v: k for k, v in ids.items()}
    kept = []
    for z in zaps:
        if not z.get("note_event"):
            z["note_event"] = event_by_id.get(z.get("id_note"))   # fill in for old entries
        author = note_authors.get(z.get("note_event"))
        if author and z["npub"] == to_npub(author):
            z["reason"] = "self-zap"
            rejected.append(z)
        else:
            kept.append(z)
    zaps = kept

    # Number the other-stuff notes that now have a zap.
    zapped = {z.get("note_event") for z in zaps}
    taken = [int(v) for v in list(sheet_ids) + [o.get("id", "") for o in others.values()]
             if str(v).isdigit() and 9000 < int(v) < 100000]
    nxt = max(taken + [9000]) + 1
    for o in sorted(others.values(), key=lambda o: o["created_at"]):
        if not o.get("id") and o["event_hex"] in zapped:
            o["id"] = str(nxt)
            nxt += 1
            ids[o["event_hex"]] = o["id"]
    for z in zaps + rejected:
        o = others.get(z.get("note_event"))
        if o:
            z["id_note"] = o.get("id") or "c:" + o["event_hex"][:16]
    zaps.sort(key=lambda z: (z["zap_date"], z["receipt"]))

    # Zapper profiles (kind 0): name, picture, nip05, lud16. Refreshed for
    # everyone once a day; a zapper seen for the first time is looked up at once.
    zappers, refreshed = {}, ""
    prev_zp = os.path.join(OUT_DIR, "zappers.json")
    if os.path.exists(prev_zp):
        with open(prev_zp) as f:
            prev = json.load(f)
        zappers, refreshed = prev.get("zappers", {}), prev.get("refreshed", "")
    all_npubs = sorted({z["npub"] for z in zaps})
    today_utc = datetime.now(timezone.utc).strftime("%Y-%m-%d")
    # Daily refresh; also run it now if some profile was never NIP-05 checked.
    daily = refreshed[:10] != today_utc or any("nip05_ok" not in z for z in zappers.values())
    wanted = all_npubs if daily else [n for n in all_npubs if n not in zappers]
    if wanted:
        pubs = [bech32_decode(n)[1].hex() for n in wanted]
        prof_filters = [{"kinds": [0], "authors": pubs[i:i + CHUNK], "limit": LIMIT} for i in range(0, len(pubs), CHUNK)]
        profiles = {}
        for ev in await query_all(prof_filters):
            if ev["pubkey"] not in profiles or ev["created_at"] > profiles[ev["pubkey"]]["created_at"]:
                profiles[ev["pubkey"]] = ev
        for pk, ev in profiles.items():
            try:
                c = json.loads(ev["content"])
            except Exception:
                continue
            zappers[to_npub(pk)] = {
                "display_name": c.get("display_name") or c.get("name") or "",
                "picture": c.get("picture") or "",
                "nip05": c.get("nip05") or "",
                "lud16": c.get("lud16") or "",
                "updated": today_utc,
                "_pk": pk,
            }
        # Verify NIP-05 for the profiles just fetched (purple tick on the site).
        checks = {n: z for n, z in zappers.items() if "_pk" in z}
        with concurrent.futures.ThreadPoolExecutor(max_workers=10) as ex:
            futs = {ex.submit(nip05_ok, z["nip05"], z["_pk"]): n for n, z in checks.items() if z["nip05"]}
            for fut, n in futs.items():
                checks[n]["nip05_ok"] = fut.result()
        for z in checks.values():
            z.setdefault("nip05_ok", False)
            del z["_pk"]
        print(f"nip05: {sum(1 for z in checks.values() if z['nip05_ok'])} of {len(checks)} verified")
        if daily:
            refreshed = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%MZ")
        print(f"profiles: asked {len(wanted)} ({'daily refresh' if daily else 'new zappers only'}), got {len(profiles)}")

    now = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%MZ")
    with open(os.path.join(OUT_DIR, "zaps.json"), "w") as f:
        json.dump({"generated": now, "zaps": [
            {k: z.get(k) for k in ("id_note", "npub", "sats", "zap_date", "receipt", "receipt_pubkey",
                                   "note_event", "bolt11", "first_seen")} for z in zaps
        ], "rejected": [
            {k: z.get(k) for k in ("id_note", "npub", "sats", "zap_date", "receipt", "receipt_pubkey",
                                   "note_event", "bolt11", "first_seen", "reason")} for z in rejected
        ], "note_authors": note_authors}, f, indent=1)
    with open(notes_path, "w") as f:
        json.dump({"generated": now, "notes": sorted(outings.values(), key=lambda n: int(n["id"])),
                   "others": sorted(others.values(), key=lambda o: o["created_at"]),
                   "miners": sorted(miners.values(), key=lambda m: m["created_at"])},
                  f, indent=1, ensure_ascii=False)
    with open(os.path.join(OUT_DIR, "zappers.json"), "w") as f:
        json.dump({"generated": now, "refreshed": refreshed, "zappers": zappers}, f, indent=1, ensure_ascii=False)
    try:
        print("data.json totals:", build_data(now, zaps, zappers, outings, others))
    except Exception as e:
        print(f"! data.json not written: {e}", file=sys.stderr)   # never stops the zap data

    # Comparison with the sheet, zap by zap
    manual = sheet_zaps()
    names = sheet_names()
    for npub, info in zappers.items():
        names.setdefault(npub, info.get("display_name") or "")
    def who(npub):
        return names.get(npub) or (npub[:12] + "…" if npub else "anonymous")
    # Rule: several zaps from the same account on the same note count as ONE
    # zap (sats added up). zaps.json keeps every receipt; the merge happens
    # wherever zaps are counted.
    def merge(pairs):
        tot = {}
        for npub, sats in pairs:
            tot[npub] = tot.get(npub, 0) + sats
        return list(tot.items())
    manual = {n: merge(v) for n, v in manual.items()}
    auto = {}
    for z in zaps:
        auto.setdefault(z["id_note"], []).append((z["npub"], z["sats"]))
    auto = {n: merge(v) for n, v in auto.items() if n in sheet_ids}   # compare sheet notes only
    in_sheet = [n for n in manual if n in ids.values()]
    lines = [f"# Zaps: sheet vs relays ({now})", "",
             f"- Notes checked: {len(ids)}",
             f"- Sheet: {sum(len(manual[n]) for n in in_sheet)} zaps, "
             f"{sum(s for n in in_sheet for _, s in manual[n]):,} sats",
             f"- Relays: {sum(len(v) for v in auto.values())} zaps, {sum(z['sats'] for z in zaps):,} sats "
             f"({len(zaps)} receipts)",
             "",
             "Zaps are counted one per account per note (sats added up). "
             "Each differing note lists what is found on only one side.",
             ""]
    def sort_key(n):
        return (0, int(n)) if n.isdigit() else (1, n)
    diff = 0
    for n in sorted(set(ids.values()), key=sort_key):
        m, a = sorted(manual.get(n, [])), sorted(auto.get(n, []))
        if m == a:
            continue
        diff += 1
        only_m, only_a = list(m), []
        for x in a:
            if x in only_m:
                only_m.remove(x)
            else:
                only_a.append(x)
        sm, sa = sum(s for _, s in m), sum(s for _, s in a)
        tag = "same sats" if sm == sa else f"{sa - sm:+,} sats on relays"
        lines.append(f"### {n} — sheet {len(m)} zaps / {sm:,} · relays {len(a)} zaps / {sa:,} ({tag})")
        for npub, sats in only_m:
            lines.append(f"- only in sheet: {who(npub)} {sats:,}")
        for npub, sats in only_a:
            lines.append(f"- only on relays: {who(npub)} {sats:,}")
        lines.append("")
    lines.insert(5, f"- Notes that differ: {diff}")
    n_self = sum(1 for z in rejected if z.get("reason") == "self-zap")
    lines.insert(6, f"- Receipts rejected: {len(rejected)} (wrong signer {len(rejected) - n_self}, self-zap {n_self})")
    # Which sources found the zaps we kept (a zap can come from several)
    counted, only = {}, {}
    for z in zaps:
        srcs = SOURCES.get(z["receipt"], set())
        for src in srcs:
            counted[src] = counted.get(src, 0) + 1
        if len(srcs) == 1:
            s1 = next(iter(srcs))
            only[s1] = only.get(s1, 0) + 1
    lines += ["## Sources (this run)", "", "| source | zaps found | found only there |", "|---|---|---|"]
    for src in sorted(counted, key=lambda k: -counted[k]):
        lines.append(f"| {src} | {counted[src]} | {only.get(src, 0)} |")
    lines += ["", "## Trusted signers", ""] + [f"- {x}" for x in signer_notes]
    if rejected:
        lines += ["", "## Rejected receipts", "",
                  "| note | from | sats | date | reason | signer |", "|---|---|---|---|---|---|"]
        for z in rejected:
            lines.append(f"| {z.get('id_note')} | {who(z['npub'])} | {z['sats']:,} | {z['zap_date']} | {z.get('reason', '')} | {(z.get('receipt_pubkey') or '')[:8]}… |")
    # Stage 2 section: outings read from your notes
    lines += ["", "## Your outing notes (automatic)", "",
              f"- Found on relays (with memory): {len(outings)}",
              f"- Not in the sheet yet (shown on the site from the note): {len(new_outings)}"]
    lines += [f"- {x}" for x in notes_info]
    if new_outings:
        lines += ["", "| outing | date | bags | min | spot | photo | check |", "|---|---|---|---|---|---|---|"]
        for n in new_outings:
            lines.append(f"| {n['id']} | {n['date']} | {n['bags']:g} | {n['minutes']} | {n['spot_id'] or '—'} | "
                         f"{'yes' if n['image_url'] else 'no'} | {'; '.join(n['problems']) or 'ok'} |")
    lines += ["", "## Other Trash Miners (stage 3)", ""]
    lines += [f"- {x}" for x in miners_info]
    pend = sorted((m for m in miners.values() if not m["approved"]), key=lambda m: m["created_at"])
    done = [m for m in miners.values() if m["approved"]]
    lines.append(f"- Waiting for your {APPROVAL_EMOJI}: {len(pend)} · approved: {len(done)}")
    if pend:
        lines += ["", "| trash miner | date | type | note | check |", "|---|---|---|---|---|"]
        for m in pend:
            lines.append(f"| {m['id_outer']} | {m['date']} | {m['kind']} | https://njump.me/{m['event_id']} | "
                         f"{'; '.join(m['problems']) if m['kind'] == 'outing' and m['problems'] else 'ok'} |")
    shown = sorted((o for o in others.values() if o.get("id")), key=lambda o: int(o["id"]))
    lines += ["", "## Your other-stuff notes (automatic)", "",
              f"- #Sats4Trash notes without an outing number: {len(others)} not in the sheet",
              f"- Shown on the site (at least one zap): {len(shown)}"]
    if shown:
        lines += ["", "| id | date | note |", "|---|---|---|"]
        lines += [f"| {o['id']} | {o['date']} | {o['event_id'][:16]}… |" for o in shown]
    lines += ["", "## Primal cache check", ""]
    if unmatched:
        lines += ["Receipts Primal returned for a note that point to another event (not counted):", "",
                  "| asked for | from | sats | receipt points to |", "|---|---|---|---|"]
        for note, z, ev in unmatched:
            lines.append(f"| {note} | {who(z['npub']) if z else '?'} | {z['sats'] if z else '?'} | "
                         f"{(z or {}).get('note_event') or '(no e tag)'} |")
    else:
        lines.append("- Every receipt Primal returned matched its note.")
    odd = {ids[h]: k for h, k in CACHE_KINDS.items() if h in ids}
    if odd:
        lines.append("- Other event kinds Primal sent (note: kinds): " +
                     "; ".join(f"{n}: {k}" for n, k in sorted(odd.items(), key=lambda x: sort_key(x[0]))[:40]))
    with open(os.path.join(OUT_DIR, "report.md"), "w") as f:
        f.write("\n".join(lines) + "\n")
    print(f"done: {len(zaps)} zaps, {len(zappers)} profiles, {diff} notes differ")

if __name__ == "__main__":
    asyncio.run(main())
