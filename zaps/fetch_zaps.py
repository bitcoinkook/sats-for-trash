"""Sats for Trash — stage 1 of automatic data: zaps straight from Nostr.

Reads the note ids from the Google Sheet (Notes and no_notes tabs), asks
several relays for the zap receipts (kind 9735) that point at those notes,
and writes:

  zaps.json     every zap found: id_note, npub, sats, zap_date, receipt id
  zappers.json  name / picture / nip05 / lud16 of every sender (kind 0)
  report.md     sheet vs relays, note by note, so the two can be compared
                before the site switches over

The site is NOT changed by this script. Trust Me Bro payments stay manual.
"""
import asyncio, csv, io, json, os, re, sys, time
from datetime import datetime, timezone
from zoneinfo import ZoneInfo
import urllib.request

import websockets  # pip install websockets

SHEET_ID = "1DRyYO2rM-hkRgXzJebkKYk5bj_BZaemFYZOU_7VnNJE"
RELAYS = [
    "wss://relay.damus.io",
    "wss://nos.lol",
    "wss://relay.primal.net",
    "wss://relay.nostr.band",
    "wss://nostr.wine",
]
OUT_DIR = os.environ.get("S4T_DATA_DIR", "data")
TZ = ZoneInfo("Atlantic/Canary")
CHUNK = 100          # note ids per REQ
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

async def query_all(flt_list):
    """Runs every filter on every relay; returns unique events by id."""
    seen = {}
    tasks = [query(r, f) for r in RELAYS for f in flt_list]
    for evs in await asyncio.gather(*tasks):
        for ev in evs:
            seen[ev["id"]] = ev
    return list(seen.values())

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
    totals = {}
    for r in sheet("Zaps")[1:]:
        if len(r) > 2 and r[0].strip():
            try:
                sats = int(float(r[2] or 0))
            except ValueError:
                continue
            t = totals.setdefault(r[0].strip(), [0, 0])
            t[0] += 1
            t[1] += sats
    return totals

# ── main ───────────────────────────────────────────────────────────────────
async def main():
    os.makedirs(OUT_DIR, exist_ok=True)
    ids = note_ids()
    print(f"{len(ids)} notes in the sheet")
    hexes = list(ids)
    filters = [{"kinds": [9735], "#e": hexes[i:i + CHUNK]} for i in range(0, len(hexes), CHUNK)]
    receipts = await query_all(filters)
    print(f"{len(receipts)} zap receipts from relays")

    zaps, seen_invoices = [], set()
    for ev in receipts:
        z = parse_receipt(ev)
        if not z or z["note_event"] not in ids:
            continue
        key = z["bolt11"] or z["receipt"]
        if key in seen_invoices:        # same payment published twice
            continue
        seen_invoices.add(key)
        z["id_note"] = ids[z["note_event"]]
        zaps.append(z)
    zaps.sort(key=lambda z: (z["zap_date"], z["receipt"]))

    # Sender profiles (kind 0), newest per pubkey
    pubs = sorted({bech32_decode(z["npub"])[1].hex() for z in zaps})
    prof_filters = [{"kinds": [0], "authors": pubs[i:i + CHUNK]} for i in range(0, len(pubs), CHUNK)]
    profiles = {}
    for ev in await query_all(prof_filters):
        if ev["pubkey"] not in profiles or ev["created_at"] > profiles[ev["pubkey"]]["created_at"]:
            profiles[ev["pubkey"]] = ev
    zappers = {}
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
        }

    now = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%MZ")
    with open(os.path.join(OUT_DIR, "zaps.json"), "w") as f:
        json.dump({"generated": now, "zaps": [
            {k: z[k] for k in ("id_note", "npub", "sats", "zap_date", "receipt", "receipt_pubkey")} for z in zaps
        ]}, f, indent=1)
    with open(os.path.join(OUT_DIR, "zappers.json"), "w") as f:
        json.dump({"generated": now, "zappers": zappers}, f, indent=1, ensure_ascii=False)

    # Comparison with the sheet
    manual = sheet_zaps()
    auto = {}
    for z in zaps:
        t = auto.setdefault(z["id_note"], [0, 0])
        t[0] += 1
        t[1] += z["sats"]
    lines = [f"# Zaps: sheet vs relays ({now})", "",
             f"- Notes checked: {len(ids)}",
             f"- Sheet: {sum(v[0] for k, v in manual.items() if k in ids.values())} zaps, "
             f"{sum(v[1] for k, v in manual.items() if k in ids.values()):,} sats",
             f"- Relays: {len(zaps)} zaps, {sum(z['sats'] for z in zaps):,} sats", "",
             "| note | sheet zaps | sheet sats | relay zaps | relay sats |", "|---|---|---|---|---|"]
    diff = 0
    def sort_key(n):
        return (0, int(n)) if n.isdigit() else (1, n)
    for n in sorted(set(ids.values()), key=sort_key):
        m, a = manual.get(n, [0, 0]), auto.get(n, [0, 0])
        if m != a:
            diff += 1
            lines.append(f"| {n} | {m[0]} | {m[1]:,} | {a[0]} | {a[1]:,} |")
    lines.insert(5, f"- Notes that differ: {diff}")
    with open(os.path.join(OUT_DIR, "report.md"), "w") as f:
        f.write("\n".join(lines) + "\n")
    print(f"done: {len(zaps)} zaps, {len(zappers)} profiles, {diff} notes differ")

if __name__ == "__main__":
    asyncio.run(main())
