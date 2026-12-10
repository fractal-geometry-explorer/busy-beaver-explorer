"""Write the deep chain2x runs of this screen into the machines' status.json and README.md (idempotent).

usage: python3 tools/py/chain2/screen_f08_so/apply_claims.py [--check]"""
import json, os, re, sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "..", "holdouts")
MARK = "(chain2x, F08/shift-overflow screen)"
README_HEAD = "## chain2x run (10 December 2026)"
# machine, mirrored?, mantissa, exponent, minutes of the deep run (0: the 90-second screen only), record before
RUNS = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "deep_runs.json")))["runs"]


def html(m, e):
    return "%s&middot;10<sup>%d</sup>" % (m, e)


def claim(r):
    side = "the mirror image of the machine (left and right swapped)" if r["mirror"] else "the machine as written"
    how = ("in a %d-minute run" % r["minutes"]) if r["minutes"] else "in the 90-second screen"
    return {"level": "trusted", "title": "No halt in the first %s steps %s" % (html(r["mant"], r["exp"]), MARK),
            "text": ("Exact split-tape simulation with <code>chain2x.cpp</code> on %s (one side memoised by region, the "
                     "other a chain of transducers, every assumed response checked, failures replayed by plain "
                     "simulation), from blank tape, %s. Its tapes equal plain C simulation (<code>tools/c/tapeat.c</code>) "
                     "at 10 events up to about 10<sup>10</sup> steps. The longest earlier run reached %s." %
                     (side, how, r["before"])),
            "where": "<code>tools/py/chain2/screen_f08_so/README.md</code>"}


def apply(r, check):
    p = os.path.join(ROOT, r["machine"], "status.json")
    raw = open(p).read()
    s = json.loads(raw)
    ind, ea = next(((i, e) for i in (1, 2) for e in (False, True) if json.dumps(s, indent=i, ensure_ascii=e) + "\n" == raw),
                   (1, False))
    claims = [c for c in s["claims"] if MARK not in c.get("title", "")]
    at = None
    for i, c in enumerate(claims):
        if c.get("title", "").startswith("No halt in") and c.get("level") in ("kernel", "native", "trusted"):
            at = i + 1
    if at is None:
        at = next((i for i, c in enumerate(claims) if c.get("level") in ("heuristic", "open")), len(claims))
    claims.insert(at, claim(r))
    new = dict(s, claims=claims, generated=False)
    rp = os.path.join(ROOT, r["machine"], "README.md")
    txt = open(rp).read()
    txt = re.sub(r"\n" + re.escape(README_HEAD) + r"\n.*?(?=\n## |\Z)", "", txt, flags=re.S).rstrip("\n") + "\n"
    side = "its mirror image (`--mirror`)" if r["mirror"] else "the machine as written"
    txt += ("\n%s\n\nThe split-tape engine `tools/py/chain2/chain2x.cpp`, run exactly on %s from blank tape, reaches "
            "%s·10^%d steps without a halt (%s; the longest earlier run reached %s). Its event tapes equal plain C "
            "simulation up to about 10^10 steps. See `tools/py/chain2/screen_f08_so/README.md`.\n" %
            (README_HEAD, side, r["mant"], r["exp"],
             ("%d-minute run" % r["minutes"]) if r["minutes"] else "90-second screen",
             re.sub(r"<sup>(\d+)</sup>", r"^\1", r["before"]).replace("&middot;", "·").replace("<code>", "`").replace("</code>", "`")))
    if check:
        return new == s and txt == open(rp).read()
    json.dump(new, open(p, "w"), indent=ind, ensure_ascii=ea)
    open(p, "a").write("\n")
    open(rp, "w").write(txt)
    return True


if __name__ == "__main__":
    check = "--check" in sys.argv
    bad = [r["machine"] for r in RUNS if not apply(r, check)]
    if bad:
        print("stale:", bad); sys.exit(1)
    print("ok", len(RUNS))
