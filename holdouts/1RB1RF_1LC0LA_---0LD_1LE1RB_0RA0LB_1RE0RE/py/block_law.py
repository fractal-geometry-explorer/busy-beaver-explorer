#!/usr/bin/env python3
"""The map on the long blocks between two visits to the left end, checked on the accelerated run from blank tape.

At a left end visit the tape is a list of stretches of one 6-cell word (in different rotations), cut by short
separators.  Take the stretches of more than 50 words, longest (rightmost) first: a_0, a_1, a_2, ...  Between two visits
every stretch except the last (a_0) and the short ones at the front changes by a product of the two linear rules

    P:  a_i -> 3/2 a_i - 1/2 a_(i+1)          Q:  a_i -> 2 a_i - a_(i+1)

(a_(i+1) is the neighbour on the left) up to a bounded number of words.  The longest one follows
a_0 -> 4/3 a_0 - 1/2 a_1 in a P and 4/3 a_0 - a_1 in a Q, checked on the pairs with a single P or Q.  For each pair of visits the script tries
P^i Q^j for i, j <= 4 and prints how many stretches of at least 10^4 words fit to within 200 words.

usage: block_law.py [MACRO_STEPS]"""
import math
import os
import sys
from collections import Counter
from fractions import Fraction as F

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tools", "py", "bbtools"))
from rleaccel_rec import RecSim  # noqa: E402

M = "1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE"


def mul(p, q):
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def visits(max_macro):
    s, out = RecSim(M, 6, back=1), []
    while s.nmacro < max_macro and s.halted is None and s.nonhalt is None and s.overflow is None:
        s.run(s.nmacro + 1)
        if s.d == -1 and len(s.L) == 1:
            a = [c for _, c in s.R[1:] if c > 50]
            lg = math.log10(max(s.steps, 1))
            if out and lg - out[-1][0] < 0.02:
                continue                        # the second of two visits a few steps apart
            out.append((lg, a))
    return out


def main():
    ev = visits(int(float(sys.argv[1])) if len(sys.argv) > 1 else 52684)
    P, Q = [F(3, 2), F(-1, 2)], [F(2), F(-1)]
    table = {}
    for i in range(5):
        for j in range(5):
            p = [F(1)]
            for f in [P] * i + [Q] * j:
                p = mul(p, f)
            table[i, j] = p
    pairs, kinds, fit, total, worst = 0, Counter(), 0, 0, 0
    top = Counter()
    for (_, a), (_, b) in zip(ev, ev[1:]):
        if len(a) < 6 or len(b) < 6:
            continue
        best = None
        for k, p in table.items():
            for off in (-1, 0, 1):
                diffs = [abs(sum(c * a[i + n] for n, c in enumerate(p)) - b[i + off])
                         for i in range(1, len(a) - len(p) + 1) if a[i] >= 10 ** 4 and 0 <= i + off < len(b)]
                ok = [x for x in diffs if x < 200]
                if len(diffs) >= 2 and (best is None or len(ok) * best[1] > best[0] * len(diffs)
                                        or len(ok) * best[1] == best[0] * len(diffs) and len(diffs) > best[1]):
                    best = (len(ok), len(diffs), k, max(ok, default=0))
        if best is None:
            continue
        pairs += 1
        fit += best[0]
        total += best[1]
        if best[0] == best[1]:
            kinds[best[2]] += 1
            worst = max(worst, best[3])
            if best[2] in ((1, 0), (0, 1)):
                rest = abs(F(4, 3) * a[0] - a[1] * (F(1, 2) if best[2] == (1, 0) else 1) - b[0])
                top["P" if best[2] == (1, 0) else "Q", rest < 200] += 1
    print("run to 10^%.2f steps, %d left end visits" % (ev[-1][0], len(ev)))
    print("pairs compared %d, every stretch fits in %d; stretches fitted %d of %d; largest rest %s words"
          % (pairs, sum(kinds.values()), fit, total, float(worst)))
    for k in "PQ":
        print("longest stretch over a single %s: %d of %d fit" % (k, top[k, True], top[k, True] + top[k, False]))
    for (i, j), n in kinds.most_common():
        print("  P^%d Q^%d: %d pairs" % (i, j, n))


if __name__ == "__main__":
    main()
