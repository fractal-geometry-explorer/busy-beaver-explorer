"""Markdown table of the batch results. usage (from tools/py): python3 -m smtinv.examples.lean_maps_report OUTDIR"""
import glob
import json
import sys

rows = []
for f in sorted(glob.glob(sys.argv[1] + "/*.json")):
    d = json.load(open(f))
    h, dm = d.get("halt"), d.get("domain")

    def cell(x):
        if x is None:
            return "-"
        s = x["status"]
        if s == "invariant":
            return "**invariant** (%d classes, %d ineq., %.0f s)" % (x["classes"], x["inequalities"], x["seconds"])
        if s == "none":
            if "bad_regions" in x:
                return "none: %d of %d bad cases excluded; %s" % (len(x["bad_excluded"]), x["bad_regions"], x["why"])
            return "none: " + x["why"]
        if s == "bad-reachable":
            return "the run reaches case %s at step %s" % (x["event"][1], x["event"][2])
        return s + ": " + x.get("error", "")[:80]
    st = d.get("status", "")
    rows.append("| %s | `%s` `%s` | %s | %s | %s |" % (d["machine"], d["file"], d["entry"],
                st + (": " + d.get("error", "")[:90] if st else "ok"), cell(h), cell(dm)))
print("| machine | Lean map | export | halting question | domain lemma (halts go to a sink) |")
print("|---|---|---|---|---|")
print("\n".join(rows))
