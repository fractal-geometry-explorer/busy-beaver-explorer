#!/usr/bin/env python3
"""Apply the 5 December 2026 refresh to machines' status.json (leads-50 item 45).

usage: python3 apply.py REPO NOTES.json [--dry]
NOTES.json: {machine: {"next": "...", "summary": optional, "extra": optional sentence, "open": optional new
             open-claim text}}
Adds (or replaces) the claim "What the December screens found", a deeper-run claim when fresh/<M>.txt beats the
ledger, the next step in the open claim and in an explainer section "next", and bumps "asof".
"""
import json, math, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO, NOTES = sys.argv[1], sys.argv[2]
DRY = "--dry" in sys.argv
H = os.path.join(REPO, "holdouts")
DIG = json.load(open(os.path.join(HERE, "digest", "all.json")))
EXT = json.load(open(os.path.join(H, "external.json")))["machines"]
ASOF = "Status as of 5 December 2026."
SCREEN_TITLE = "What the December screens found"
FU = "holdouts/recent-proofs/followup/"


def f(x):
    try:
        return float(x)
    except (TypeError, ValueError):
        return None


def pow10(v):
    """10^v as page HTML: 1.2·10<sup>8</sup>, or 10<sup>7,514</sup> for large v."""
    if v < 30:
        e = int(math.floor(v))
        m = 10 ** (v - e)
        return f"{m:.1f}&middot;10<sup>{e}</sup>"
    return f"10<sup>{int(v):,}</sup>"


def fresh(M):
    p = os.path.join(HERE, "fresh", M + ".txt")
    if not os.path.exists(p):
        return None
    t = open(p).read()
    m = re.findall(r"log10steps ([\d.]+)", t)
    ks = [l for l in t.split("\n") if l.startswith("K ")]
    last = ks[-1] if ks else ""
    if not m:
        return None
    return float(m[-1]), last


def deepest_claim(claims):
    best = 0
    for c in claims:
        if c["level"] not in ("trusted", "kernel", "native"):
            continue
        t = c["title"]
        if not re.search(r"(?i)no halt", t):
            continue
        for a, e in re.findall(r"(?:(\d+(?:\.\d+)?)\s*(?:&middot;|·|&times;|×))?\s*10<sup>([\d,]+)</sup>", t):
            v = int(e.replace(",", "")) + (math.log10(float(a)) if a else 0)
            best = max(best, v)
        for n in re.findall(r"first ([\d,]{5,}) steps", t):
            best = max(best, math.log10(int(n.replace(",", ""))))
    return best


def screens(M):
    d = DIG.get(M, {})
    sw = d.get("sw", {})
    parts = []
    a = (sw.get("auto-sweep.tsv") or [{}])[0]
    if f(a.get("log10_steps")):
        parts.append(f"The best-mode accelerator (<code>rleaccel_rec.py auto</code>, 120 s, every block size and back "
                     f"width raced) reached {pow10(f(a['log10_steps']))} steps with no halt and no proved cycle "
                     f"(<code>auto-sweep.tsv</code>).")
    elif a.get("result") == "timeout":
        parts.append("The best-mode accelerator (<code>rleaccel_rec.py auto</code>, 120 s) did not finish its "
                     "opening race (<code>auto-sweep.tsv</code>).")
    c = (sw.get("collatz-rules.tsv") or [None])[0]
    if c:
        parts.append(f"It finds {c.get('collatz_rules')} one-cycle Collatz rules (each checked against direct runs, "
                     f"no mismatch), which take a 30 s run from {pow10(f(c['log10_steps_30s_without']))} to "
                     f"{pow10(f(c['log10_steps_30s_with']))} steps (<code>collatz-rules.tsv</code>).")
    af = (sw.get("affine-sweep.tsv") or [None])[0]
    if af and (int(af.get("affine_rules", 0) or 0) or int(af.get("affine_rules_2", 0) or 0)):
        parts.append(f"Affine (multiplying) cycle rules: {max(int(af.get('affine_rules', 0) or 0), int(af.get('affine_rules_2', 0) or 0))} "
                     f"found (<code>affine-sweep.tsv</code>).")
    o = (sw.get("order-splits.tsv") or [None])[0]
    if o and f(o.get("log10_steps_with_order_splits")) and f(o.get("log10_steps_without")):
        parts.append(f"Order splits take the accelerator from {pow10(f(o['log10_steps_without']))} to "
                     f"{pow10(f(o['log10_steps_with_order_splits']))} steps (<code>order-splits.tsv</code>).")
    dj = (sw.get("drain-jumps.tsv") or [None])[0]
    if dj and f(dj.get("log10_steps_j_30s")):
        parts.append(f"Drain jumps: {pow10(f(dj['log10_steps_j_30s']))} steps in 30 s (<code>drain-jumps.tsv</code>).")
    rs = (sw.get("rsim-checked-deep-600s.tsv") or [None])[0]
    if rs and f(rs.get("log10_600s")):
        parts.append(f"The reduced-system simulator, checked against the machine, ran to {pow10(f(rs['log10_600s']))} "
                     f"steps in 600 s (<code>rsim-checked-deep-600s.tsv</code>).")
    gl = sw.get("globcycle-sweep.tsv") or []
    if gl:
        parts.append("No whole-tape translated cycle (<code>globcycle</code>, " +
                     ", ".join(f"K = {g.get('K')}" for g in gl) + ").")
    iq = (sw.get("iqs-sweep.tsv") or [None])[0]
    if iq:
        how = {"LIMIT": "stopped at its loop limit", "TIMEOUT": "timed out"}.get(iq.get("status"), iq.get("status", "").lower())
        parts.append(f"Quick_Sim's proof system leaves it undecided ({how} after {int(iq.get('loops') or 0):,} loops; "
                     f"<code>iqs-sweep.tsv</code>).")
    L = d.get("lev")
    if L:
        if L.get("pass"):
            parts.append(f"The level screen passes: the run's history at a tape end compresses like a counter with "
                         f"levels (K = {L.get('K')}, deepest level {L.get('max_depth')}, compression "
                         f"{L.get('compression')}; <code>holdouts/levgram.json</code>).")
        else:
            parts.append(f"The level screen does not pass (no counter with levels at a tape end; "
                         f"<code>holdouts/levgram.json</code>).")
    closed = []
    tg = (sw.get("token-grammar-sweep.tsv") or [None])[0]
    if tg:
        closed.append("token grammars")
    if sw.get("one-counter-ctl-sweep.tsv"):
        closed.append("one-counter closed languages")
    if closed:
        parts.append("Closed-language searches (" + ", ".join(closed) + ", weighted FAR) do not close.")
    fz = (sw.get("fuzzscreen-sweep.tsv") or [None])[0]
    if fz and fz.get("raw_signals"):
        parts.append(f"Random-tape screen: {fuzz_plain(fz['raw_signals'])} (<code>fuzzscreen-sweep.tsv</code>; a "
                     f"signal, not a proof).")
    e = EXT.get(M, {})
    red = []
    if e.get("dm_stack", {}).get("compiled"):
        red.append(f"a stack reduction (PR {e['dm_stack']['pr']})")
    if e.get("dm_onesided", {}).get("compiled"):
        red.append(f"a one-sided word-stack reduction (PR {e['dm_onesided']['pr']}, 5 December)")
    if e.get("dm_wordrun", {}).get("compiled"):
        red.append(f"a word-run reduction (PR {e['dm_wordrun']['pr']})")
    if e.get("dm_odometer", {}).get("compiled"):
        red.append(f"an odometer reduction (PR {e['dm_odometer']['pr']})")
    if red:
        parts.append("Reduced systems: DeepMind's Lean files, compiled here, give " + " and ".join(red) + ".")
    return " ".join(parts)


def fuzz_plain(raw):
    out = []
    for part in raw.split("; "):
        m = re.match(r"blocklang: iid and markov block resamples never halt \(unif (\d+)%\)", part)
        if m:
            out.append(f"tapes resampled from its own blocks never halt, while uniform random tapes halt {m.group(1)}% of the time")
            continue
        if part.startswith("robust: single and triple flips never halt"):
            out.append("its own tape with one or three cells flipped never halts")
            continue
        m = re.match(r"lattice: defects on lattice mod ([\d,]+) never halt \(lat\d+ (\d+)%\)", part)
        if m:
            out.append(f"defects placed on a lattice mod {m.group(1).replace(',', ', ')} never halt (off the lattice {m.group(2)}% halt)")
            continue
        m = re.match(r"gaps: .*?(\d+)% of (\d+) defect gaps divisible by (\d+)", part)
        if m:
            out.append(f"{m.group(1)}% of the {m.group(2)} gaps between defects of its own tape are multiples of {m.group(3)}")
            continue
        m = re.match(r"order: markov never halts but iid does \((\d+)%\)", part)
        if m:
            out.append(f"Markov resamples of its blocks never halt, i.i.d. ones do ({m.group(1)}%), so the order of the blocks matters")
            continue
        if part.startswith("inert"):
            out.append("not even uniform random tapes halt")
            continue
        out.append(part)
    return "; ".join(out)


def section_html(next_text):
    return f"<p><b>Next step (5 December 2026).</b> {next_text}</p>"


def scrub(t):
    """Drop references to the project's internal lead numbers, which a page reader cannot look up."""
    t = re.sub(r"\s*\((?:see )?[Ll]ead \d+ of the 5 December list\)", "", t)
    t = re.sub(r"[Ll]ead \d+ of the 5 December list[:,]?\s*", "", t)
    return t[:1].upper() + t[1:] if t else t


def apply(M, note):
    note = {k: scrub(v) if isinstance(v, str) else v for k, v in note.items()}
    p = os.path.join(H, M, "status.json")
    raw = open(p).read()
    st = json.loads(raw)
    ind = len(raw.split("\n")[1]) - len(raw.split("\n")[1].lstrip(" "))
    st["asof"] = ASOF
    if note.get("summary"):
        st["summary"] = note["summary"]
    claims = [c for c in st["claims"] if c["title"] != SCREEN_TITLE and "auto 180</code>" not in c.get("where", "")]
    text = screens(M)
    if note.get("extra"):
        text += " " + note["extra"]
    scr = {"level": "trusted", "title": SCREEN_TITLE, "text": text,
           "where": f"<code>{FU}</code> (sweeps of 3 and 4 December, read for this machine on 5 December 2026)"}
    fr = fresh(M)
    run = None
    if fr and fr[0] > deepest_claim(claims) + 0.5:
        v, last = fr
        km = re.search(r"\bK (\S+)", last)
        run = {"level": "trusted", "title": f"No halt in the first {pow10(v)} steps",
               "text": f"The best-mode accelerator <code>rleaccel_rec.py auto</code> (run-length blocks with proved "
                       f"cycle rules, every jump exact) ran 180 s on 5 December 2026 without a halt"
                       + (f", ending at setting <code>{km.group(1)}</code>" if km else "") + ".",
               "where": f"<code>python3 tools/py/bbtools/rleaccel_rec.py {M} auto 180</code>"}
    # insert before the open claim
    oi = next((i for i, c in enumerate(claims) if c["level"] == "open"), len(claims))
    new = ([run] if run else []) + [scr]
    claims[oi:oi] = new
    oc = next((c for c in claims if c["level"] == "open"), None)
    if note.get("next"):
        if oc is not None:
            base = note.get("open") or re.sub(r"\s*<b>Next step \(5 December 2026\)\.</b>.*$", "", oc["text"])
            oc["text"] = base + f" <b>Next step (5 December 2026).</b> {note['next']}"
        ex = st.setdefault("explainer", {})
        secs = [s for s in ex.setdefault("sections", []) if s.get("id") != "next"]
        sec = {"id": "next", "eyebrow": "Next", "heading": "What to try next",
               "html": [section_html(note["next"])]}
        oi2 = next((i for i, s in enumerate(secs) if s.get("id") == "open"), None)
        if oi2 is None:
            # after the last hand-written section, before the generic "shape" and "related" ones
            oi2 = next((i for i, s in enumerate(secs) if s.get("id") in ("shape", "related-machines")), len(secs))
        else:
            oi2 += 1
        secs.insert(oi2, sec)
        ex["sections"] = secs
    st["claims"] = claims
    if DRY:
        print(json.dumps({"M": M, "run": run, "screens": text, "next": note.get("next")}, indent=1))
    else:
        with open(p, "w") as fh:
            json.dump(st, fh, indent=ind or 1, ensure_ascii=False)
            fh.write("\n")
    return bool(run)


notes = json.load(open(NOTES))
n = sum(apply(M, v) for M, v in notes.items())
print(len(notes), "machines refreshed;", n, "deeper runs added")
