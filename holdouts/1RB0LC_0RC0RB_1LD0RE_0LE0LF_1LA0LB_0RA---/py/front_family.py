"""The shallow front of every F05 machine: collect the runs of front.py and write their results into the records.

front.py (folder of 1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LB---) runs a machine for 2,500 left-end events with the
exact map fastdeep.py, then follows the first 150 blocks, jumping over clean rounds, until its trust is used up.
A halt needs a new drift d = b(i+1) - 5 b(i) within about 10 of 0, and a new drift is a sum of neighbouring drifts
of size s, so its chance to fall there is put at 10/s (generous: at most 19 classes (b(i) mod 18, d) halt, that is
about 2/s).  `heuristic_odds` is the sum over the new drifts after event 2,500.  A heuristic, not a proof.

usage: python3 front_family.py collect DIR      DIR holds front.py's output MACHINE.json -> data/front_family.json
       python3 front_family.py apply            write the claim, the odds and a README paragraph for all machines
"""
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
HOLD = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
import frames  # noqa: E402

DATA = os.path.join(os.path.dirname(HERE), "data", "front_family.json")
KEYS = ("machine", "start_event", "start_steps_digits", "start_f_events", "start_f_reads_one", "trust", "result",
        "end_log10_event", "changes", "new_drifts", "smallest_new_drift", "smallest_relative_new_drift",
        "heuristic_odds", "seconds")
FRONT = "holdouts/1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LB---/py/front.py"
SELF = "holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---"
ASOF = "27 December 2026"
MARK = ("<!-- F05 front -->", "<!-- end F05 front -->")


def collect(src):
    rows = []
    for r in frames.FAMILY:
        with open(os.path.join(src, r[0] + ".json")) as f:
            d = json.load(f)
        assert d["result"] == "trust used up", (r[0], d["result"])
        assert d["start_f_reads_one"] == 0, r[0]
        rows.append({k: d[k] for k in KEYS})
    with open(DATA, "w") as f:
        json.dump({"description": "front.py on the 40 machines of family F05 (py/front_family.py collect); "
                                  "start_steps_digits estimates the step count at start_event",
                   "rows": rows}, f, indent=0)
        f.write("\n")
    for r in rows:
        print(r["machine"], r["start_steps_digits"], r["end_log10_event"], r["smallest_new_drift"], r["heuristic_odds"])
    print("sum of the odds", sum(r["heuristic_odds"] for r in rows))


def sci(x, html=True):
    e = math.floor(math.log10(x))
    m = round(x / 10 ** e)
    if m == 10:
        m, e = 1, e + 1
    return f"{m}&middot;10<sup>{e}</sup>" if html else f"{m}\u00b710^{e}"


def apply():
    with open(DATA) as f:
        rows = json.load(f)["rows"]
    for r in rows:
        m, odds = r["machine"], r["heuristic_odds"]
        d, e = r["start_steps_digits"] - 1, r["end_log10_event"]
        small = f"{int(r['smallest_new_drift']):,}"
        path = os.path.join(HOLD, m, "status.json")
        with open(path) as f:
            raw = f.read()
        s = json.loads(raw)
        claim = {
            "level": "trusted", "tag": "F05-front",
            "title": f"No halt in {r['start_event']:,} returns to the left end, nor later in the first blocks",
            "text": f"The family's exact map, here without step counts, finds no halt in the first "
                    f"{r['start_event']:,} returns of the head to the left end (about 10<sup>{d}</sup> steps): F is entered "
                    f"{r['start_f_events']:,} times and always reads 0. From there only the first {r['trust']} blocks were followed, "
                    f"to return number 10<sup>{e:.1f}</sup> (rounds without a merge jumped in closed form): no halt there either. "
                    f"The smallest new drift b(i+1) &minus; 5&middot;b(i) made on the way is {small} in size; a halt needs one within "
                    f"about 10 of 0. If merges make drifts spread evenly over their size, the chance of a halt after return "
                    f"{r['start_event']:,} is below about {sci(odds)}; that last step is a heuristic, not a proof.",
            "where": f"<code>{FRONT}</code>, <code>{SELF}/py/front_family.py</code>, <code>{SELF}/data/front_family.json</code>"}
        cl = [c for c in s["claims"] if c.get("tag") != "F05-front"]
        at = max(i for i, c in enumerate(cl) if c.get("tag") == "F05") + 1
        s["claims"] = cl[:at] + [claim] + cl[at:]
        h = s["halting_odds"]
        h.update({
            "asof": ASOF, "log10_p_ever": round(math.log10(odds), 1),
            "p_ever": f"below about {sci(odds, False)} (heuristic): no halt in the first 10^{d} steps, and the drifts "
                      f"made later in the first {r['trust']} blocks are all at least {small}",
            "p_hunt": "negligible", "outlook": "unlikely", "route": "proof", "target": "receding",
            "model": "A halt needs a drift b(i+1) - 5*b(i) within about 10 of 0 when a block runs out. A merge makes a "
                     "new drift from its neighbours' drifts; if it is spread evenly over their size s, the chance is "
                     "at most 10/s. The sum over the merges of the first blocks after left-end event 2,500 is the figure "
                     "given; sizes grow with the elapsed time, so later merges add almost nothing.",
            "proof": "A proof needs an arithmetic reason that the drifts made at merges never nearly cancel; neither a "
                     "residue nor a monotone margin gives one.",
            "basis": "front.py on the whole family, 27 December 2026 (data/front_family.json in the folder of "
                     "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---); replaces the distance to the halting arms of the "
                     "step map, which measured the shape of the map and not the drifts",
            "confidence": "medium"})
        out = json.dumps(s, indent=1, ensure_ascii="\\u" in raw) + ("\n" if raw.endswith("\n") else "")
        with open(path, "w") as f:
            f.write(out)
        para = (f"{MARK[0]}\n\n**The first blocks, followed further (trusted, 27 December 2026).** No halt in the first "
                f"{r['start_event']:,} returns to the left end (about 10^{d} steps, {r['start_f_events']:,} entries into F, all reading 0), "
                f"and none in the first {r['trust']} blocks up to return 10^{e:.1f}. The smallest new drift on the way is {small}; "
                f"a halt needs one within about 10 of 0, so the chance of a halt is put below about {sci(odds, False)} (heuristic). "
                f"Table for all 40 machines: `{SELF}/data/front_family.json` (`py/front_family.py`).\n\n{MARK[1]}\n")
        path = os.path.join(HOLD, m, "README.md")
        with open(path) as f:
            t = f.read()
        if MARK[0] in t:
            a, b = t.index(MARK[0]), t.index(MARK[1]) + len(MARK[1]) + 1
            t = t[:a] + para + t[b:]
        else:
            k = t.index("<!-- end F05 -->") + len("<!-- end F05 -->\n")
            t = t[:k] + "\n" + para + t[k:]
        with open(path, "w") as f:
            f.write(t)
    print("wrote", len(rows), "machines")


if __name__ == "__main__":
    collect(sys.argv[2]) if sys.argv[1] == "collect" else apply()
