"""How many increments the tail of 1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC--- (2a) or 1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---
(2b) gets per cycle, seen from the rarest place where F turns.

usage: python3 cyclecheck.py WINDOWS.txt   (WINDOWS.txt from c/tailwin.c, as for tailcheck.py)

For each window, the F positions are tried from the least visited up (at least 4 visits). At each visit of a position s the cells
right of s+off (off = 1, 2, 3) are read as digits and markers (`|` = 0101, see tailinc.py). The position fits when the symbols up to
some marker are the same at every visit (the fixed row) and the digits after it go from one visit to the next by exactly k increments
(inc_marked applied k times, trailing zeros ignored), with one k for the whole window. Prints the window, the position, the offset, the
fixed row, k and the number of visit pairs; then how many windows fit."""
import collections
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tailcheck import parse, windows
from tailinc import inc_marked

KMAX = 300


def fits(recs, s, off):
    seq = [parse(tp[h - lo + off:], 0)[0] for _, h, lo, tp in recs if h == s]
    if len(seq) < 4:
        return None
    for cut in range(1, len(seq[0])):
        if len({x[:cut] for x in seq}) != 1:
            break
        if seq[0][cut - 1] != "|":
            continue
        suf = [x[cut:] for x in seq]
        for k in range(1, KMAX):
            good = True
            for a, b in zip(suf, suf[1:]):
                for _ in range(k):
                    a = inc_marked(a)
                if a.rstrip(".") != b.rstrip("."):
                    good = False
                    break
            if good:
                return seq[0][:cut], k, len(suf) - 1
    return None


def main():
    tot = good = 0
    for ws, recs in windows(sys.argv[1]):
        cnt = collections.Counter(h for _, h, _, _ in recs)
        found = None
        for s, c in sorted(cnt.items(), key=lambda x: (x[1], x[0])):
            if c < 4:
                continue
            for off in (1, 2, 3):
                r = fits(recs, s, off)
                if r:
                    found = (s, off) + r
                    break
            if found:
                break
        tot += 1
        good += found is not None
        if found:
            s, off, row, k, n = found
            print(f"{ws:>14} position {s:>4} +{off}: fixed row {row:<22} {k:>3} increments per visit ({n} pairs)")
        else:
            print(f"{ws:>14} no position fits")
    print(f"{good} of {tot} windows fit")


if __name__ == "__main__":
    main()
