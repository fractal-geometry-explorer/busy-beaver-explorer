"""Rewrite ../lean/Pieces.lean: the pieces of one sweep, for lean/SweepAll.lean (the sweep for any even number of counters).

usage: python3 holdouts/MACHINE/py/pieces.py        (from the repository root; then lean/check.sh)

A sweep starts with the head in F at the right end.  `start` turns the last counter and sends C left; `left` takes C
over one counter (and its separator); `mark10` / `mark00` turn at the marker and send F right; `pair` takes F over two
counters; `finish` takes F over the last counter back to the right end; `finish_odd` takes F over the last two\ncounters when their number is odd, and `start0` starts the sweep after that.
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
    ("p_finish_odd", "L F> 1 (01)^c 0 0 1 (01)^e+2 0^inf", "L 1 (01)^c 0 1 0 0 (10)^e+1 1 0 0 F> 0^inf",
     "With an odd number of counters: F crosses the last two and is back at the right end, one cell further right."),
    ("p_start0", "L 0 (01)^n+1 0 0 F> 0^inf", "L C> 0 0 (10)^n 0 1 0 1 0 0^inf",
     "The next sweep after an odd one: the empty cell pair at the right end is a new counter 0, and C starts left."),
    ("p_finish0", "L F> 1 0 1 0^inf", "L 1 0 1 0 F> 0^inf", "F crosses an empty last counter, which becomes 2."),
    ("p_mark000", "L (01)^x+1 0 0 C> 0 (01)^n 0 0 1 R", "L (01)^x+1 0 1 0 (01)^n 0 0 F> 1 R",
     "At the gap 000 (left by an event): the counter left of it gains one and the gap closes to a separator."),
    ("p_mark100", "L (01)^x+1 1 0 C> 0 (01)^n 0 0 1 R", "L (01)^x+1 1 1 0 (01)^n 0 0 F> 1 R", "At the gap 100: it becomes 110."),
    ("p_mark110", "L (01)^x+1 1 1 C> 0 (01)^n 0 0 1 R", "L (01)^x+1 0 0 (10)^n 1 0 0 F> 1 R",
     "At the gap 110: it becomes 000 and the first counter gains one."),
    ("p_wall", "0^inf C> 0 (01)^n 0 0 1 R", "0^inf 1 0 (01)^n 0 0 F> 1 R", "No marker left: C turns at the blank tape."),
    ("p_turn0", "L 0 C> 0 (01)^n 0 0 1 R", "L 1 0 (01)^n 0 0 F> 1 R",
     "The turn at any gap ending in 00 (the cell left of the separator is 0), whatever lies beyond."),
    ("p_turn11", "L 1 1 C> 0 (01)^n 0 0 1 R", "L 0 0 (10)^n 1 0 0 F> 1 R",
     "The turn at any gap ending in 110, and at the gap 10 behind a counter (whose last cell is the other 1)."),
    ("p_finish_odd0", "L F> 1 (01)^c 0 0 1 0 1 0^inf", "L (10)^c 1 0 1 0 0 1 0 0 F> 0^inf",
     "After an odd sweep with an even number of counters: F crosses the last counter and the empty one."),
    ("single_10_end", "L (01)^a+1 1 0 (01)^e+1 0 F> 0^inf", "L (01)^a 0 0 0 1 0 (10)^e+1 1 0 0 F> 0^inf",
     "A whole sweep with one counter behind the gap 10."),
    ("single_10_after_odd", "L (01)^a+1 1 0 (01)^e+1 0 0 F> 0^inf", "L (01)^a 0 0 0 1 (01)^e 0 0 1 0 1 0 F> 0^inf",
     "A whole sweep with one counter behind the gap 10, after an odd sweep."),
    ("single_00_end", "L (01)^a+1 0 0 (01)^e+1 0 F> 0^inf", "L (01)^a+1 1 0 0 (10)^e+1 1 0 0 F> 0^inf",
     "A whole sweep with one counter behind the gap 00."),
    ("single_00_after_odd", "L (01)^a+1 0 0 (01)^e+1 0 0 F> 0^inf", "L (01)^a+1 1 0 (01)^e 0 0 1 0 1 0 F> 0^inf",
     "A whole sweep with one counter behind the gap 00, after an odd sweep."),
    ("single_000_end", "L (01)^a+1 0 0 0 (01)^e+1 0 F> 0^inf", "L (01)^a+1 0 1 0 0 (10)^e+1 1 0 0 F> 0^inf",
     "A whole sweep with one counter behind the gap 000."),
    ("single_000_after_odd", "L (01)^a+1 0 0 0 (01)^e+1 0 0 F> 0^inf", "L (01)^a+1 0 1 0 (01)^e 0 0 1 0 1 0 F> 0^inf",
     "A whole sweep with one counter behind the gap 000, after an odd sweep."),
    ("single_100_end", "L (01)^a+1 1 0 0 (01)^e+1 0 F> 0^inf", "L (01)^a+1 1 1 0 0 (10)^e+1 1 0 0 F> 0^inf",
     "A whole sweep with one counter behind the gap 100."),
    ("single_100_after_odd", "L (01)^a+1 1 0 0 (01)^e+1 0 0 F> 0^inf", "L (01)^a+1 1 1 0 (01)^e 0 0 1 0 1 0 F> 0^inf",
     "A whole sweep with one counter behind the gap 100, after an odd sweep."),
    ("single_110_end", "L (01)^a+1 1 1 0 (01)^e+1 0 F> 0^inf", "L (01)^a+1 0 0 1 0 (10)^e+1 1 0 0 F> 0^inf",
     "A whole sweep with one counter behind the gap 110."),
    ("single_110_after_odd", "L (01)^a+1 1 1 0 (01)^e+1 0 0 F> 0^inf", "L (01)^a+1 0 0 1 (01)^e 0 0 1 0 1 0 F> 0^inf",
     "A whole sweep with one counter behind the gap 110, after an odd sweep."),
    ("single_wall_end", "0^inf (01)^e+1 0 F> 0^inf", "0^inf 1 0 0 (10)^e+1 1 0 0 F> 0^inf",
     "A whole sweep with one counter behind the gap wall (no marker left)."),
    ("single_wall_after_odd", "0^inf (01)^e+1 0 0 F> 0^inf", "0^inf 1 0 (01)^e 0 0 1 0 1 0 F> 0^inf",
     "A whole sweep with one counter behind the gap wall (no marker left), after an odd sweep."),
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
