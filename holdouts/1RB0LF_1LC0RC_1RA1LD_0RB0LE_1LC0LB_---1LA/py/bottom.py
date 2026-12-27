"""The right end of the base-4 wall counter 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA: a period of 14 cycles and what a merge higher up does to it.

A cycle is one pass of the top through its states (the walls are U again after it); two digits are born in it.  Digit i (from
the left) loses 4^(i-1) words per cycle, so its life is run/4^(i-1), in cycles.  From the exact state at 4.79*10^63 steps:

steady    lives of the last digits after each of 15 cycles (event engine).  After 14 cycles the end of the tape is back at
          ... 3897.33 3911.33 4608, with one digit more; the digits left behind have lives 14 apart.
phases    The digit in front of the last evenly spaced stretch is given a short life, so that it runs out in the middle of
          the period, at 28 different moments (two periods).  Prints the digits left behind the old stretch when the end of the
          tape is back at 4608.  The run that ends is 1 mod 16.
kinds     The same at one moment, for the 8 odd remainders mod 16 of the run that ends: there are two kinds of merge.

usage: python3 bottom.py steady | phases | kinds      (15 s, 2 min, 1 min)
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
    return float(Fraction(d[i][1], 4 ** (i - 1)))


def cycles(run):
    """the digits after every cycle"""
    while True:
        old = run.D
        assert not run.step(), "halt"
        if sum(w == "U" for w, _ in run.D) > sum(w == "U" for w, _ in old) + 1:
            yield run.D


def home(d):
    return abs(life(d, len(d) - 1) - 4608) < 0.04


def base():
    """the first state with at least 70 digits whose last digit has life 4608"""
    js = json.load(open(os.path.join(HERE, "state_4.79e63.json")))
    run = Run(E, [(w, int(x)) for w, x in js["digits"]], int(js["last"]), js["end"], int(js["steps"]), 0)
    next(d for d in cycles(run) if len(d) > 70 and home(d))
    return run


def merge(p, rest=1):
    """digit CUT runs out p cycles into the period, with a run = rest mod 16; cycles until the end is back, digits, lives"""
    run = base()
    d = list(run.D)
    k = int((80 + Fraction(2 * p + 1, 2)) * 4 ** (CUT - 1))
    d[CUT] = d[CUT][0], k - k % 16 + rest
    for n, new in enumerate(cycles(Run(E, d, run.L, run.end, 0, 0))):
        if n > 78 and life(new, CUT) > 10 ** 4 and home(new):        # the short digit is gone
            return n - 80 - p, len(new), [life(new, i) for i in range(CUT - 2, len(new))]


def main():
    if sys.argv[1] == "steady":
        run = base()
        print(len(run.D), "digits, last lives", ["%.3f" % life(run.D, i) for i in range(len(run.D) - 8, len(run.D))])
        for n, d in zip(range(1, 16), cycles(run)):
            print(n, len(d), ["%.3f" % life(d, i) for i in range(len(d) - 8, len(d))])
        return
    if sys.argv[1] == "kinds":
        with mp.Pool(4) as pool:
            for r, (n, size, x) in zip(range(1, 16, 2), pool.starmap(merge, [(0, r) for r in range(1, 16, 2)], chunksize=1)):
                print(f"run {r} mod 16: back after {n} cycles, {size} digits, lives from digit {CUT - 2} on",
                      ["%.2f" % v for v in x[:5]], "...", ["%.2f" % v for v in x[-3:]])
        return
    with mp.Pool(4) as pool:
        rows = pool.map(merge, range(28), chunksize=1)
    rows = [(n, x[max(i for i in range(5, len(x)) if abs(x[i] - x[i - 1] - 56) < 0.08) + 1:]) for n, _, x in rows]
    for p in range(14):
        a, b = rows[p][1], rows[p + 14][1]
        print(p, "back after", rows[p][0], "cycles; left behind", ["%.2f" % x for x in a],
              "; one period later the same" if len(a) == len(b) and all(abs(x - y) < 0.004 for x, y in zip(a, b)) else f"; DIFFERENT {b}")


if __name__ == "__main__":
    main()
