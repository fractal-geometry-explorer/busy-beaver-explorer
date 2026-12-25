#!/usr/bin/env python3
"""Watch the accelerated run from blank tape for the warning sign of a halt: the word 00100 standing on one side of
the head.  The tape is read after every macro step in a window of three runs (two copies each) on both sides of the
head, plus the block the head carries, so the word is seen when at least part of it has left the two 6-cell blocks
the head is working in.

usage: halt_sign.py [MAX_MACRO] [SECONDS]     (blocks of 6 with a back symbol, tools/py/bbtools/rleaccel_rec.py)"""
import math
import os
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tools", "py", "bbtools"))
from rleaccel_rec import RecSim  # noqa: E402

M = "1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE"
K = 6
SIGN = "00100"


def side_words(s):
    """the cells left and right of the head, in tape order, cut to the window"""
    def cells(runs):
        return [format(sym, "06b") * (2 if c == -1 or c >= 2 else 1) for sym, c in runs]
    left = "".join(cells([r for r in s.L[1:]][-3:]))
    right = "".join(cells([r for r in s.R[1:]][-3:][::-1]))
    back = format(s.q & (1 << K) - 1, "06b")
    return (left + back, right) if s.d == 1 else (left, back + right)


def main():
    max_macro = int(float(sys.argv[1])) if len(sys.argv) > 1 else 200000
    budget = float(sys.argv[2]) if len(sys.argv) > 2 else 60
    sys.set_int_max_str_digits(0)
    s, t0, seen, first = RecSim(M, K, back=1), time.time(), 0, None
    while s.nmacro < max_macro and s.halted is None and s.nonhalt is None and s.overflow is None:
        s.run(s.nmacro + 1)
        a, b = side_words(s)
        if SIGN in a or SIGN in b:
            seen += 1
            first = first or (s.nmacro, s.steps, a, b)
        if s.nmacro % 1000 == 0 and time.time() - t0 > budget:
            break
    print("macro steps", s.nmacro, "log10(steps) %.2f" % math.log10(s.steps), "macro steps with the sign:", seen,
          "HALT" if s.halted else s.nonhalt or s.overflow or "no halt")
    if first:
        print("first at macro step %d, step %d: %s <head> %s" % first)


if __name__ == "__main__":
    main()
