"""Rewrite ../lean/Pieces.lean: the pieces of one sweep, for lean/SweepAll.lean (the sweep for any even number of counters).

usage: python3 holdouts/MACHINE/py/pieces.py        (from the repository root; then lean/check.sh)

A sweep starts with the head in F at the right end.  `start` turns the last counter and sends C left; `left` takes C
over one counter (and its separator); `mark10` / `mark00` turn at the marker and send F right; `pair` takes F over two
counters; `finish` takes F over the last counter back to the right end.
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools", "py"))
from bbtools import symtm  # noqa: E402
from bbtools.machine import Machine  # noqa: E402

M = "1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE"
PIECES = [
    ("p_start", "L 0 (01)^n+1 0 F> 0^inf", "L C> 0 (01)^n+1 0 1 0^inf", "The last counter, at the right end: F turns and C starts left."),
    ("p_left", "L 0 (01)^n+1 C> 0 R", "L C> 0 (01)^n 0 0 1 R", "C crosses one counter and its left separator going left."),
    ("p_mark10", "L (01)^a+1 1 C> 0 (01)^n 0 0 1 R", "L (01)^a 0 0 0 (10)^n 1 0 0 F> 1 R",
     "At the marker 10: a loses one, the marker turns to 00, and F crosses the first counter going right."),
    ("p_mark00", "L (01)^a+1 0 C> 0 (01)^n 0 0 1 R", "L (01)^a+1 1 0 (01)^n 0 0 F> 1 R",
     "At the marker 00: the marker turns to 10, and F crosses the first counter going right."),
    ("p_pair", "L F> 1 (01)^n 0 0 1 (01)^m 0 0 1 R", "L 1 (01)^n+1 0 (01)^m 0 0 F> 1 R", "F crosses two counters going right."),
    ("p_finish", "L F> 1 (01)^n+1 0 1 0^inf", "L 1 (01)^n+2 0 F> 0^inf", "F crosses the last counter and is back at the right end."),
]


def main():
    m = Machine.parse(M)
    th = [symtm.prove(m, name, start, end, doc=doc, rotate=True, count_first=True, max_seg=40)[0]
          for name, start, end, doc in PIECES]
    lean = os.path.join(HERE, "..", "lean")
    ns = re.search(r"namespace (\w+)", open(os.path.join(lean, "Machine.lean")).read()).group(1)
    doc = (f"# {M}: the pieces of a sweep\n\nProved for every count and every tape around them by "
           "`tools/py/bbtools/symtm.py` (the folder's `py/pieces.py` rewrites this file); `SweepAll.lean` puts them together.")
    with open(os.path.join(lean, "Pieces.lean"), "w") as f:
        f.write(symtm.rules_file("Machine", ns, th, doc))


if __name__ == "__main__":
    main()
