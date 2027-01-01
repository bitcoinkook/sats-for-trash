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

async def primal_cache_zaps(hexes):
    """Zap receipts per note from Primal's cache (one request per note)."""
    found = {}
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
                            if msg[0] == "EVENT" and msg[1] == sub and msg[2].get("kind") == 9735:
                                found[msg[2]["id"]] = msg[2]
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
    for ev in receipts:
        z = parse_receipt(ev)
        if not z or z["note_event"] not in ids:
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
    with open(os.path.join(OUT_DIR, "zappers.json"), "w") as f:
        json.dump({"generated": now, "refreshed": refreshed, "zappers": zappers}, f, indent=1, ensure_ascii=False)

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
    auto = {n: merge(v) for n, v in auto.items()}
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
    with open(os.path.join(OUT_DIR, "report.md"), "w") as f:
        f.write("\n".join(lines) + "\n")
    print(f"done: {len(zaps)} zaps, {len(zappers)} profiles, {diff} notes differ")

if __name__ == "__main__":
    asyncio.run(main())
