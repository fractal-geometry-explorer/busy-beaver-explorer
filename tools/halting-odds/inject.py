"""Write the halting_odds field into each machine's status.json (text insertion before "claims", so the rest of
the file is untouched). Usage: python3 tools/halting-odds/inject.py ."""
import json, os, sys, glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from odds_data import ROWS, ASOF
import odds_nearmiss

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
    "unknown": "No random model yet.",
    "blocked": "The halting arm's neighbours occur all the time and the arm never: a local invariant on the list heads "
               "(a parity or a bound) is the natural lemma, and a proof must also handle the rare events that could "
               "break it.",
    "receding": "Approaches to the halting arms die out as the numbers grow; a size or monotonicity lemma on the "
                "list heads is the natural route.",
}


def entry(r, asof=ASOF):
    M, lg, pe, ph, outlook, route, tk, model, basis = r[:9]
    if len(r) > 9:  # optional 10th field: the date of a row updated after ASOF
        asof = r[9]
    return {"asof": asof, "log10_p_ever": lg, "p_ever": pe, "p_hunt": ph, "outlook": outlook, "route": route,
            "target": tk, "model": model, "proof": PROOF[tk], "basis": basis}


def main(repo):
    paths = {}
    for f in glob.glob(os.path.join(repo, "holdouts/*/status.json")) + glob.glob(os.path.join(repo, "*/status.json")):
        with open(f) as fh:
            paths[json.load(fh)["machine"]] = f
    rows = [(r, ASOF) for r in ROWS] + [(r, odds_nearmiss.ASOF) for r in odds_nearmiss.ROWS
                                          if r[0] not in {x[0] for x in ROWS}]
    for r, asof in rows:
        f = paths[r[0]]
        with open(f) as fh:
            s = fh.read()
        d = json.loads(s)
        e = entry(r, asof)
        if "halting_odds" in d:
            start = s.rindex("\n", 0, s.index('"halting_odds": {')) + 1
            ind = s.index('"halting_odds"', start) - start
            close = "\n" + " " * ind + "},\n"
            end = s.index(close, start) + len(close)
            s = s[:start] + s[end:]
        i = s.index('"claims": [')
        j = s.rindex("\n", 0, i) + 1
        ind = i - j
        block = json.dumps({"halting_odds": e}, indent=ind, ensure_ascii=False)[2:-2] + ",\n"
        s = s[:j] + block + s[j:]
        d2 = json.loads(s)
        assert d2["halting_odds"] == e and {k: v for k, v in d2.items() if k != "halting_odds"} == \
            {k: v for k, v in d.items() if k != "halting_odds"}, f
        with open(f, "w") as fh:
            fh.write(s)
    print(len(rows), "status files written")


if __name__ == "__main__":
    main(sys.argv[1])
