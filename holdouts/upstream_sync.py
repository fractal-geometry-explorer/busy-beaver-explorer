#!/usr/bin/env python3
"""Compare each machine's status.json with the outside decisions recorded in external.json.

    python3 holdouts/upstream_sync.py            # report; exit 1 if any page is behind or contradicts upstream
    python3 holdouts/upstream_sync.py --fix      # also rewrite the stale wording that can be fixed mechanically
    python3 holdouts/upstream_sync.py --json     # the report as JSON

external.json is the record of what bbchallenge (the 448 list), busycoq (merged and open pull requests) and
DeepMind's cryptids decided; the daily upstream watch keeps it current. This script checks the pages against it:

  behind      an outside verdict (merged in busycoq, off the 448 list, a cryptids Halt/NonHalt file, the wiki,
              another outside proof) but the page has no "decision"
  conflict    the page's decision differs from an outside verdict
  merged      the verdict still calls a proof open / unreviewed / not merged, but external.json says it was merged
  stale       a decided page still says "Nobody knows" (intro, explainer lede), opens a verdict paragraph with
              "The question is open", or keeps an open ledger claim "Does it halt from blank tape?" that does not say
              it is about this repository's own work
  undecided   the verdict starts "It halts" / "It never halts" but the page has no "decision"

--fix rewrites only the 'merged' and 'stale' wording (and the date line of each page it touches); 'behind',
'conflict' and 'undecided' need a person to write the verdict. Rebuild the touched pages afterwards with
python3 holdouts/build_pages.py M.
"""
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
H = os.path.join(ROOT, "holdouts")
VERB = {"halts": "halts", "nonhalting": "never halts"}
MONTHS = "January February March April May June July August September October November December".split()


def nice_date(d):
    """'2026-11-27' or '27 November 2026' -> '27 November 2026'."""
    m = re.fullmatch(r"(\d{4})-(\d\d)-(\d\d)", d or "")
    return f"{int(m[3])} {MONTHS[int(m[2]) - 1]} {m[1]}" if m else (d or "")


def status_path(m):
    p = os.path.join(H, m, "status.json")
    if os.path.exists(p):
        return p
    for d in sorted(os.listdir(ROOT)):
        q = os.path.join(ROOT, d, "status.json")
        if d.startswith("bb6-") and os.path.exists(q):
            with open(q) as f:
                if json.load(f).get("machine") == m:
                    return q
    return None


def outside_claims(x):
    """[(source, claim)] for every outside verdict in an external.json entry (open pull requests excluded)."""
    out = []
    if (x.get("merged") or {}).get("claim") in VERB:
        out.append(("busycoq BB6 #%s" % x["merged"].get("pr", "maintainer"), x["merged"]["claim"]))
    off = x.get("off_448") or x.get("off_465") or x.get("off_515") or {}
    if off.get("claim") in VERB:
        out.append(("off the 448 list", off["claim"]))
    dm = x.get("deepmind")
    if isinstance(dm, dict) and dm.get("kind") in VERB:
        out.append(("cryptids" + (" main" if dm.get("main") or not dm.get("pr") else " PR %s" % dm["pr"]), dm["kind"]))
    for k in ("wiki_solved", "external_proof"):
        if (x.get(k) or {}).get("claim") in VERB:
            out.append((k, x[k]["claim"]))
    return out


def text(s):
    return re.sub(r"<[^>]+>", "", re.sub(r"<sup>(.*?)</sup>", r"^\1", s or ""))


OPEN_V = re.compile(r"^<b>(The question is open|Open)")
OPEN_CLAIM = re.compile(r"^Does it halt")
NOBODY = re.compile(r"^Nobody knows")


def stale_parts(s):
    out = []
    computed = s.get("decision_level") == "trusted"   # a computed verdict: the ledger rightly keeps the proof open
    if s.get("intro") and NOBODY.match(s["intro"][0]):
        out.append("intro")
    if NOBODY.match(s.get("explainer", {}).get("lede", "")):
        out.append("lede")
    for i, v in enumerate([] if computed else s.get("verdict", [])):
        if OPEN_V.match(v):
            out.append("verdict[%d]" % i)
    for c in [] if computed else s.get("claims", []):
        if c.get("level") == "open" and OPEN_CLAIM.match(c.get("title", "")) and "own" not in c["title"]:
            out.append("claim '%s'" % c["title"])
    return out


# phrases that call a proof open although external.json records it merged
BUSYCOQ_UNREVIEWED = "busycoq's maintainer has not yet reviewed it."
BUSYCOQ_OPEN = re.compile(r"(Busycoq pull request (\d+) \([^()]*?); open, not merged\)")
CRYPTIDS_OPEN = re.compile(r"(cryptids pull request (\d+)</a> \([^()]*?); open, not merged into their main branch\)")


def merged_phrases(v0, x):
    g, dm = x.get("merged") or {}, x.get("deepmind") if isinstance(x.get("deepmind"), dict) else {}
    hits = []
    if g and BUSYCOQ_UNREVIEWED in v0:
        hits.append("busycoq")
    m = BUSYCOQ_OPEN.search(v0)
    if m and g and str(g.get("pr")) == m[2]:
        hits.append("busycoq")
    m = CRYPTIDS_OPEN.search(v0)
    if m and dm.get("main") and str(dm.get("pr")) == m[2]:
        hits.append("cryptids")
    return hits


def busycoq_merge_words(g):
    w = f"merged into the BB6 branch on {nice_date(g['date'])} (commit {g['commit']})"
    if g.get("revised"):
        w += ", after rewriting it"
        if g.get("rechecked"):
            w += "; the merged version was rebuilt here too"
    return w


def fix_merged(v0, x):
    g = x.get("merged") or {}
    dm = x.get("deepmind") if isinstance(x.get("deepmind"), dict) else {}
    if g:
        v0 = v0.replace(BUSYCOQ_UNREVIEWED, "busycoq's maintainer " + busycoq_merge_words(g).replace("merged", "merged it", 1) + ".")
        v0 = BUSYCOQ_OPEN.sub(lambda m: m[1] + "; " + busycoq_merge_words(g) + ")" if str(g.get("pr")) == m[2] else m[0], v0)
    if dm.get("main"):
        mn = dm["main"]
        w = f"merged into their main branch on {mn['date']}" + (f" (merge commit {mn['merge']})" if mn.get("merge") else "")
        if mn.get("identical") is False:
            w += ", revised before merging; the merged version was rebuilt here too" if mn.get("rechecked") else ", revised before merging"
        v0 = CRYPTIDS_OPEN.sub(lambda m: m[1] + "; " + w + ")" if str(dm.get("pr")) == m[2] else m[0], v0)
    return v0


def proof_lang(v0):
    m = re.match(r"<b>Decided by an outside (\w+) proof", v0)
    return m[1] if m else None


def fix_stale(s, dec):
    v0 = (s.get("verdict") or [""])[0]
    lang = proof_lang(v0)
    if not lang:
        return []      # the first verdict paragraph does not state the outside decision: needs a person
    done = []
    verb = VERB[dec]
    if s.get("intro") and NOBODY.match(s["intro"][0]):
        new, n = re.subn(r"^Nobody knows whether (this six-state(?:, two-symbol)? Turing machine) halts when started on a "
                         r"blank tape: it is one of the holdouts left open by the bbchallenge project\.",
                         lambda m: m[1][0].upper() + m[1][1:] + " was one of the holdouts left open by the bbchallenge "
                         f"project; an outside {lang} proof has since shown that it {verb} when started on a blank tape.",
                         s["intro"][0])
        if not n:
            new, n = re.subn(r"^Nobody knows whether this six-state machine halts from blank tape\.",
                             "This six-state machine was one of the holdouts left open by the bbchallenge project; an "
                             f"outside {lang} proof has since shown that it {verb} from blank tape.", s["intro"][0])
        if n:
            s["intro"][0] = new
            done.append("intro")
    lede = s.get("explainer", {}).get("lede", "")
    m = re.match(r"Nobody knows(?: yet| whether it halts)?[.:] *", lede)
    if m:
        rest = lede[m.end():]
        s["explainer"]["lede"] = (f"It {verb}: an outside {lang} proof settles it (see the ledger). "
                                  f"What follows is what this repository found on its own. " + rest[:1].upper() + rest[1:])
        done.append("lede")
    elif lede.startswith("Nobody knows yet, but "):
        rest = lede[len("Nobody knows yet, but "):]
        s["explainer"]["lede"] = f"It {verb}: an outside {lang} proof settles it (see the ledger). Before that proof, " + rest
        done.append("lede")
    for i, v in enumerate(s["verdict"]):
        if i and OPEN_V.match(v):
            s["verdict"][i] = re.sub(r"^<b>(The question is open|Open)",
                                     lambda m: "<b>From this repository's own work alone, the question is open"
                                     if m[1] != "Open" else "<b>From this repository's own work alone: open", v)
            done.append("verdict[%d]" % i)
    for c in s.get("claims", []):
        if c.get("level") == "open" and OPEN_CLAIM.match(c.get("title", "")) and "own" not in c["title"]:
            c["title"] = c["title"] + " (this repository’s own ledger)"
            t = re.sub(r"; no proof either way is recorded here yet\.", ".", c.get("text", ""))
            t = re.sub(r"^Not known\.\s*", "", t)
            c["text"] = (f"Not decided by the results on this page alone; it is decided by an outside {lang} proof, "
                         f"which shows that it {verb} (see the verdict)." + (" From this repository's own work: " + t[:1].lower() + t[1:] if t else ""))
            done.append("claim")
    return done


def main():
    fix, as_json = "--fix" in sys.argv, "--json" in sys.argv
    with open(os.path.join(H, "external.json")) as f:
        ext = json.load(f)
    asof = "Status as of %s." % ext.get("asof", "")
    report, touched = [], []
    for m, x in ext["machines"].items():
        p = status_path(m)
        if not p:
            report.append({"machine": m, "kind": "nofolder"})
            continue
        with open(p) as f:
            raw = f.read()
        s = json.loads(raw)
        dec = s.get("decision", "open")
        oc = outside_claims(x)
        ups = {c for _, c in oc}
        src = ", ".join(sorted({k for k, _ in oc}))
        v0 = (s.get("verdict") or [""])[0]
        if ups and dec == "open":
            report.append({"machine": m, "kind": "behind", "upstream": sorted(ups), "source": src})
        elif ups and dec not in ups:
            report.append({"machine": m, "kind": "conflict", "page": dec, "upstream": sorted(ups), "source": src})
        if dec == "open" and re.match(r"<b>It (never )?halts", v0):
            report.append({"machine": m, "kind": "undecided", "verdict": text(v0)[:80]})
        changed = []
        mp = merged_phrases(v0, x)
        if mp:
            report.append({"machine": m, "kind": "merged", "where": mp})
            if fix:
                nv = fix_merged(v0, x)
                if nv != v0:
                    s["verdict"][0] = nv
                    changed.append("merged")
        if dec in VERB:
            st = stale_parts(s)
            if st:
                report.append({"machine": m, "kind": "stale", "parts": st, "outside": bool(proof_lang(v0))})
                if fix:
                    changed += fix_stale(s, dec)
        if changed:
            s["asof"] = asof
            with open(p, "w") as f:
                json.dump(s, f, indent=1, ensure_ascii=raw.isascii())
                f.write("\n")
            touched.append(m)
    bad = [r for r in report if r["kind"] in ("behind", "conflict")]
    if as_json:
        print(json.dumps({"report": report, "fixed": touched}, indent=1))
    else:
        for r in report:
            print(r.pop("kind").ljust(10), r.pop("machine"), json.dumps(r, ensure_ascii=False) if r else "")
        if fix:
            print("\nrewrote %d status.json files; rebuild with: python3 holdouts/build_pages.py %s"
                  % (len(touched), " ".join(touched)))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
