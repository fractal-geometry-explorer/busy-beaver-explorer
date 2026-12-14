"""Step counts of the cases of F (lean/Chain.lean) for 1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB.

For random small nodes, runs the machine (fref.steps_to) from the node to the node F gives (or to the halt) and fits
a linear formula in the node's numbers per case; prints each formula and whether it is exact on all 40 samples.
c/hybrid_far.cpp uses these formulas.  Needs numpy.

    python3 py/fit_steps.py
"""
import collections
import os
import random
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fref  # noqa: E402

NAMES = ['a', 'b', 'g0', 'c0', 'g1', 'c1', 'g2', 'c2']


def feats(nd):
    k, a, b, e = nd
    e = e + [(0, 0)] * 3
    return [a, b, e[0][0], e[0][1], e[1][0], e[1][1], e[2][0], e[2][1]]


def main():
    random.seed(1)
    S = collections.defaultdict(list)
    for _ in range(60000):
        k = random.choice('ddddtp')
        a = random.randint(0, 12); b = random.randint(0, 9)
        e = [(random.choice([0, 0, 1, 1, 2, 3, 4, 5, 6, 7, 9]), random.randint(0, 6)) for _ in range(random.randint(0, 3))]
        nd = (k, a, b, e) if k != 't' else ('t', random.randint(0, 9), 0, e)
        r, name = fref.F(nd)
        if r is None or len(S[name]) >= 40:
            continue
        s = fref.steps_to(nd, r)
        if r == 'halt':
            s = s[1] if s else None
        assert s is not None, (nd, r, name)          # F's move is a run of the machine
        S[name].append((nd, s))
    for name, L in sorted(S.items()):
        Fm = np.array([feats(x[0]) for x in L], float); y = np.array([x[1] for x in L], float)
        keep = [j for j in range(Fm.shape[1]) if len(set(Fm[:, j])) > 1]
        X = np.hstack([np.ones((len(L), 1)), Fm[:, keep]])
        r = np.round(np.linalg.lstsq(X, y, rcond=None)[0]).astype(int)
        print(f"{name:10s} exact={bool(np.all(X @ r == y))}  {r[0]} + " +
              ' + '.join(f'{v}*{NAMES[j]}' for v, j in zip(r[1:], keep) if v))


if __name__ == '__main__':
    main()
