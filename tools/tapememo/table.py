"""Write RESULTS.md from results.json: usage: python3 tools/tapememo/table.py"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
OUTSIDE = os.path.join(os.path.dirname(HERE), "outside")
sys.path[:0] = [OUTSIDE, os.path.join(OUTSIDE, "jump")]
import folders  # noqa: E402
import run as jump  # noqa: E402  (the runner of the jump finder)


def main():
    D, p = folders.data(), folders.pretty
    R = folders.load(HERE, "results.json")
    J = {m: jump.score(r) for m, r in folders.load(OUTSIDE, "jump", "results.json").items()}
    with open(os.path.join(HERE, "low_gain.txt")) as f:
        low = set(f.read().split())
    rows = []
    for m, r in R.items():
        ours = max(D["reach"].get(m, (0,))[0], J.get(m, 0))
        rows.append((r.get("log10_steps", 0), m, r, J.get(m), ours, D["frontier"].get(m, {}).get("log10_reach") or 0))
    rows.sort(key=lambda x: (-x[0], x[1]))
    ended = [f"`{m}` ({r['end']})" for _, m, r, *_ in rows if r.get("end") in ("halts", "never halts")]
    new = [x for x in rows if x[0] > x[4] + 0.05]
    lows = [x for x in rows if x[1] in low]
    out = ["# How far the tape-memo simulator gets", "",
           "Made by `table.py` from `results.json`. The step counts are exact, from blank tape.", "",
           f"- {len(rows)} machines: {len(lows)} on which the jump finder gained little (60 seconds each), and {len(rows) - len(lows)} other open machines (20 seconds each). "
           f"The {sum(x[2].get('asked', 0) >= 500 for x in rows)} that it helps then ran for 500 seconds.",
           f"- Machines that halt or were found to loop: {', '.join(ended) if ended else 'none'}.",
           f"- Deeper than every earlier run here in steps: {len(new)}, of them {sum(x[1] in low for x in new)} low-gain machines. "
           f"By more than a factor 10^10: {sum(x[0] > x[4] + 10 for x in new)}.",
           f"- Deeper than DeepMind's stated reach: {sum(0 < x[5] < x[0] for x in rows)} of {sum(x[5] > 0 for x in rows)}.",
           f"- Low-gain machines past 10^15 steps: {sum(x[0] > 15 for x in lows)} of {len(lows)}. On the rest the tape keeps growing with little repetition, "
           "and the tool is only a good run-length simulator.", ""]
    head = ["| Machine | This run | Jump finder | Deepest run here before | DeepMind's stated reach | Tape at the end, cells | Words |", "|---|---|---|---|---|---|---|"]
    for title, part in (("New depth records here", new), ("All other runs", [x for x in rows if x not in new])):
        out += [f"## {title}", ""] + head
        for n, m, r, j, o, t in part:
            out.append(f"| `{m}` | {p(n)} | {p(j) if j is not None else '-'} | {p(o) if o else '-'} | {p(t) if t else 'not given'} | {r.get('cells', 0):,} | {r.get('tokens', 0):,} |")
        out.append("")
    with open(os.path.join(HERE, "RESULTS.md"), "w") as f:
        f.write("\n".join(out).rstrip() + "\n")
    print("\n".join(out[:11]))


if __name__ == "__main__":
    main()
