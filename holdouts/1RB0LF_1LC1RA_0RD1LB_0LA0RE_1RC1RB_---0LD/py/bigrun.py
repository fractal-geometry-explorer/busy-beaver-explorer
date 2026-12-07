"""Runs 1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD on the run-length accelerator with Python integers.

tools/c/rleaccel.cpp (128-bit counts) stops with OVERFLOW at macro step 4,060,327, after
51,483,695,942,685,298,074,124,483,670,969,189,541,267,356,975,161,533,394,170,211 machine steps (5.14e61).
tools/py/bbtools/rleaccel.py is the same algorithm (blocks of 6 cells and a back symbol, runs crossed in one step,
cycle jumps used only after their one-cycle rule is proved symbolically for all lengths above its minimums), with
unbounded integers; at macro step 4,060,327 it gives exactly the step count above, so the two agree where both run.

usage: python3 bigrun.py SECONDS        prints a progress line every 200,000 macro steps, then the exact step count
"""
import math
import os
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../tools/py"))
from bbtools.rleaccel import Sim  # noqa: E402

M = "1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD"
s = Sim(M, 6, back=True)
t0 = time.time()
n = 0
while time.time() - t0 < float(sys.argv[1]) and s.halted is None and s.nonhalt is None:
    n += 200000
    s.run(n)
    print("macro %d  log10(steps) %.3f  log10(cells) %.1f  jumps %d  %.0f s" % (
        s.nmacro, math.log10(max(1, s.steps)), math.log10(max(1, s.width())), s.njumps, time.time() - t0), flush=True)
if s.halted:
    print("HALTED after", s.steps, "steps")
else:
    print("no halt in the first %d steps (macro %d)" % (s.steps, s.nmacro))
