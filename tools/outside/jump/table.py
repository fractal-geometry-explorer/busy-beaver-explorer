"""Write RESULTS.md: how deep the jump finder got on each machine, next to the plain runs. Called by run.py --table."""
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))
import folders  # noqa: E402
import run  # noqa: E402


def before(m, D):
    """log10 of the steps that the longest plain run of the same program stands for"""
    r, deep = D["runs"].get(m), D["deep"]["machines"].get(m)
    a = [math.log10(max(deep["macro_steps"], 1))] if deep else []
    if r:
        a += [math.log10(max(r["macro"], 1)), r["digits"] - 3 if r["wide"] else 0]
    return max(a)


def main():
    D = folders.data()
    with open(os.path.join(HERE, "results.json")) as f:
        R = json.load(f)
    rows = []
    for m, r in R.items():
        now = run.score(r, D["runs"].get(m, {}).get("wide", False))
        rows.append((now, m, r, before(m, D), D["reach"].get(m, (0,))[0], D["frontier"].get(m, {}).get("log10_reach") or 0))
    rows.sort(key=lambda x: (-x[0], x[1]))
    p = folders.pretty
    ended = [m for _, m, r, *_ in rows if r["end"] in ("stopped", "never halts")]
    level = [sum(lo <= x[0] < hi for x in rows) for lo, hi in ((0, 12), (12, 100), (100, 1000), (1000, 1e99))]
    out = ["# How far the jump finder gets", "",
           "Made by `run.py --table` from `results.json`. Depths are machine steps, as lower bounds: a number with d digits in the "
           "state means a tape of about that length, counted as 10^(d-3) steps, and every macro step is at least one step. The plain runs lasted 10 to 900 seconds each, so where no jump was found "
           "the plain run is often the deeper one. The deepest run with any model can come from a map of ours that is better "
           "suited to the machine.", "",
           f"- {len(rows)} machines, {sum(r['asked'] for _, _, r, *_ in rows) // max(len(rows), 1)} seconds each. "
           f"{sum(r['jumps'] for _, _, r, *_ in rows):,} jumps in {sum(r['moves'] for _, _, r, *_ in rows):,} moves.",
           f"- During the runs {sum(r['checked'] for _, _, r, *_ in rows):,} jumps were repeated by single steps; {sum(r['bad'] for _, _, r, *_ in rows)} did not agree.",
           f"- Halts or proofs of never halting: {', '.join(f'`{m}`' for m in ended) if ended else 'none'}.",
           f"- Deeper than the plain run of the same program: {sum(n > b + 0.05 for n, _, _, b, *_ in rows)}. "
           f"By at least a factor 1,000: {sum(n >= b + 3 for n, _, _, b, *_ in rows)}.",
           f"- Deeper than every earlier run here of that machine, with any model: {sum(n > o + 0.05 for n, _, _, _, o, _ in rows)}. "
           f"Deeper than DeepMind's stated reach: {sum(0 < t < n for n, *_, t in rows)} of {sum(t > 0 for *_, t in rows)}.",
           f"- Below 10^12 steps: {level[0]}; to 10^100: {level[1]}; to 10^1,000: {level[2]}; beyond: {level[3]}.", "",
           "| Machine | This run | Plain run of the same program | Deepest run here, any model | DeepMind's stated reach | Jumps among moves | Rules (nesting) | End |",
           "|---|---|---|---|---|---|---|---|"]
    for n, m, r, b, o, t in rows:
        out.append(f"| `{m}` | {p(n)} | {p(b)} | {p(o) if o else '-'} | {p(t) if t else 'not given'} | {r['jumps']:,} of {r['moves']:,} | "
                   f"{r['rules']} ({r['level']}) | {r['end']} |")
    with open(os.path.join(HERE, "RESULTS.md"), "w") as f:
        f.write("\n".join(out) + "\n")
    print("\n".join(out[:12]))
