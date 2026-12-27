"""The right end of the base-4 wall counter 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA: a cycle of 14 overflows and what a merge higher up does to it.

The life of digit i (from the left) is run/4^i, in units of two overflows.  From the exact state at 4.79*10^63 steps:

steady    lives of the last digits after each of 15 overflows (event engine).  After 14 overflows the end of the tape is back at
          ... 974.33 977.83 1152, with one digit more; the digits left behind have lives 3.5 apart.
phases    The digit in front of the last evenly spaced stretch is given a short life, so that it runs out in the middle of
          the 14-cycle, at 28 different moments (two rounds of the cycle).  Prints the digits left behind the old stretch when
          the end of the tape is back at 1152.

usage: python3 bottom.py steady | phases      (15 s, 2 min)
"""
import json
import multiprocessing as mp
import os
import sys
from fractions import Fraction

sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, "..", "..", "1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---", "py")]
import event_engine as E  # noqa: E402
from event_driver import Run  # noqa: E402

CUT = 41          # digits 0..40 of the state stay as they are; the last evenly spaced stretch starts at CUT + 1


def life(d, i):
    return float(Fraction(d[i][1], 4 ** i))


def overflows(run):
    """the digits after every overflow"""
    while True:
        old = run.D
        assert not run.step(), "halt"
        if sum(w == "U" for w, _ in run.D) > sum(w == "U" for w, _ in old) + 1:
            yield run.D


def home(d):
    return abs(life(d, len(d) - 1) - 1152) < 0.01


def base():
    """the first state with at least 70 digits whose last digit has life 1152"""
    js = json.load(open(os.path.join(HERE, "state_4.79e63.json")))
    run = Run(E, [(w, int(x)) for w, x in js["digits"]], int(js["last"]), js["end"], int(js["steps"]), 0)
    next(d for d in overflows(run) if len(d) > 70 and home(d))
    return run


def phase(p):
    run = base()
    d = list(run.D)
    d[CUT] = d[CUT][0], int((20 + Fraction(2 * p + 1, 8)) * 4 ** CUT) | 1
    for n, new in enumerate(overflows(Run(E, d, run.L, run.end, 0, 0))):
        if life(new, CUT) > 10 ** 5 and home(new):        # the short digit is gone
            lives = [life(new, i) for i in range(CUT + 1, len(new))]
            k = max(i for i in range(2, len(lives)) if abs(lives[i] - lives[i - 1] - 14) < 0.02)
            return n, len(new), lives[k + 1:]


def main():
    if sys.argv[1] == "steady":
        run = base()
        print(len(run.D), "digits, last lives", ["%.3f" % life(run.D, i) for i in range(len(run.D) - 8, len(run.D))])
        for n, d in zip(range(1, 16), overflows(run)):
            print(n, len(d), ["%.3f" % life(d, i) for i in range(len(d) - 8, len(d))])
        return
    with mp.Pool(4) as pool:
        rows = pool.map(phase, range(28), chunksize=1)
    for p in range(14):
        a, b = rows[p][2], rows[p + 14][2]
        print(p, "back after", rows[p][0] - 80 - p, "overflows; left behind", ["%.3f" % x for x in a],
              "; one round later the same" if len(a) == len(b) and all(abs(x - y) < 0.001 for x, y in zip(a, b)) else f"; DIFFERENT {b}")


if __name__ == "__main__":
    main()
