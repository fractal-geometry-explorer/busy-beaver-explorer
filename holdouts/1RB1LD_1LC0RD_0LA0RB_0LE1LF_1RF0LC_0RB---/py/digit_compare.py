"""Compare c/digit_jump.cpp with digit_jump.py: step count, mode and both stacks after each of the first outer moves.
usage: python3 digit_compare.py TRACE       (TRACE from digit_jump -t TRACE N)
"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from digit_jump import Run  # noqa: E402


def digest(run):
    h, p = 1469598103, 2147483647
    for a in run.L:
        h = (h * 131 + a + 1) % p
    h = (h * 131 + 77) % p
    for d, g in run.R:
        h = (h * 131 + 4 * d + g + 1) % p
    return h


run, n = Run(), 0
with open(sys.argv[1]) as f:
    for ln in f:
        a = ln.split()
        got = [str(n), str(run.t), run.m, str(digest(run))]
        if a != got:
            sys.exit("different at outer move %d: %s and %s" % (n, a, got))
        n += 1
        t = run.t
        run.step()
print("%d outer moves agree in steps, mode and stacks, up to 10^%.1f steps" % (n, math.log10(t)))
