"""Check of the closed-form halting condition at the far end (2 December 2026).

Claim, for the four top walls of the real runs (b1_2, b2_1, b1_4, b2_3), an optional first digit of run 0, a middle
gadget with run a, a digit [r]W below it and large runs further down: the tape halts exactly when the gadget is
directly below the top wall b1_2 and

    r + (1 if W is T else 0) = 2a + 1 + p,   p = 0 for [a]b2_3, 2 for [a]O [0]b2_1, 1 for [a]O [0]b1_2.

    python3 py/topformula.py [AMAX] [RMAX]
"""
import itertools
import sys

import topcases as TC

P = {'b2_3': 0, 'O b2_1': 2, 'O b1_2': 1}
G = {'b2_3': lambda a: [('b2_3', a)], 'O b2_1': lambda a: [('O', a), ('b2_1', 0)],
     'O b1_2': lambda a: [('O', a), ('b1_2', 0)]}


def main():
    amax = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    rmax = int(sys.argv[2]) if len(sys.argv) > 2 else 16
    lower = [('Z', 1000), ('Z', 3000), ('Z', 9000)]
    n = h = bad = 0
    for top in ('b1_2', 'b2_1', 'b1_4', 'b2_3'):
        for mid in (None, 'Z', 'O', 'T'):
            for g in G:
                for a in range(amax + 1):
                    for w, r in itertools.product('ZOT', range(rmax + 1)):
                        d = [(top, 0)] + ([(mid, 0)] if mid else []) + G[g](a) + [(w, r)] + lower
                        res, i, tops = TC.follow(d, 500, 40 * (amax + 2) * 30)
                        want = top == 'b1_2' and mid is None and r + (w == 'T') == 2 * a + 1 + P[g]
                        n += 1
                        h += res == 'halt'
                        if (res == 'halt') != want or res not in ('halt', 'runs on'):
                            bad += 1
                            print('MISMATCH', top, mid, g, a, r, w, res, i)
    print('%d start tapes, %d halt, %d disagree with the formula' % (n, h, bad))
    return bad == 0


if __name__ == '__main__':
    sys.exit(0 if main() else 1)
