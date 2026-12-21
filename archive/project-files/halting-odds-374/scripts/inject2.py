"""Write halting_odds into status.json for the rows in all_rows.json (text insertion before "claims").
Usage: python3 inject2.py REPO ROWS.json"""
import json, os, sys, glob
ASOF = "8 December 2026"
PROOF = {
    "power": "The halting set is a residue-type condition (a power of 2 or a relative), so an invariant on the low "
             "digits could in principle exclude it; this is where a structural proof is most plausible.",
    "exact": "Two growing numbers must coincide exactly; no congruence can exclude that, so a proof needs control of "
             "sizes along a chaotic orbit (Collatz-hard).",
    "walk": "An upward-drifting counter must return to 0 (Antihydra-type); a proof needs the parity sequence of a "
            "3/2 map, which no known method controls.",
    "coin": "If the model is right the machine halts, so no non-halting proof exists, and the halt is far beyond "
            "any computation.",
    "word": "A finite word state must reach a halting word; the model expects a halt.",
    "blocked": "The neighbours of the halting configuration occur all the time and the configuration itself never: a "
               "local invariant (a parity or a bound) is the natural lemma, and a proof must also handle the rare "
               "events that could break it.",
    "receding": "Approaches to the halting configuration die out as the numbers grow; a size or monotonicity lemma "
                "is the natural route.",
    "regular": "The decoded run has no random element: the halting configuration is excluded by the shape of the "
               "run, so a proof needs the shape as an invariant (a closed set or an induction on the decoded rules).",
    "unknown": "No random model yet.",
}
KEYS = ["log10_p_ever", "p_ever", "p_hunt", "outlook", "route", "target", "model"]


def main(repo, rows_path):
    rows = json.load(open(rows_path))
    paths = {}
    for f in glob.glob(os.path.join(repo, "holdouts/*/status.json")):
        with open(f) as fh:
            paths[json.load(fh)["machine"]] = f
    n = 0
    for M, r in rows.items():
        f = paths[M]
        s = open(f).read()
        d = json.loads(s)
        assert "halting_odds" not in d, M
        e = {"asof": ASOF, **{k: r[k] for k in KEYS}, "proof": PROOF[r["target"]], "basis": r["basis"],
             "confidence": r["confidence"]}
        i = s.index('"claims": [')
        j = s.rindex("\n", 0, i) + 1
        ind = i - j
        block = json.dumps({"halting_odds": e}, indent=ind, ensure_ascii=False)[2:-2] + ",\n"
        s = s[:j] + block + s[j:]
        d2 = json.loads(s)
        assert d2["halting_odds"] == e and {k: v for k, v in d2.items() if k != "halting_odds"} == d, f
        open(f, "w").write(s)
        n += 1
    print(n, "status files written")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
