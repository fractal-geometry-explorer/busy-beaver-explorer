"""Halting odds of 1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE--- in the random-residue model, exactly (item 48 of
leads-50-20261207, 7 December 2026).

usage: python3 tailodds.py [BOUND]      (default 20: a few seconds; 30: about 6 minutes, 52,225 tails)

The phase map acts on (M, tail); which tail comes next depends only on the tail and the residue r = (M - 5) mod 3
(lean/Map.lean, `phi`; where `phi` is not covered, `phase` of phases.py, which runs the machine).  Taking the
residues independent and uniform makes the tails a Markov chain.  This script

1. builds every tail reachable from [] with at most BOUND cells (sum of blocks + number of blocks), breadth first,
   so the distances are the exact least number of phases from [] (within the bound);
2. solves the chain with [] as renewal point (the chain is back at [] after 1.64 phases on average): the chance per
   excursion of (a) a halt and (b) a phase that `phi` does not cover, and the mean excursion length, hence the
   hazard per phase of each.  Transitions that leave the bound are counted as returns to [] (so the numbers are
   lower bounds that grow with BOUND);
3. prints the least number of phases from [] to a halt and to an uncovered phase.
"""
import collections
import sys

import numpy as np

from phases import phase
from phimap import norm, phi

BIG = 10 ** 6


def step(T, r):
    """The next tail from tail T with residue r (M large), 'H' for a halt; and whether `phi` covers the phase."""
    x = phi(3 * BIG + 5 + r, T)
    if x is not None:
        return norm(*x)[1], True
    v = phase(3 * BIG + 300 + (5 + r) % 3, T)
    return ("H" if v[0] == "halt" else norm(*v)[1]), False


def size(t):
    return sum(t) + len(t)


def explore(bound):
    succ, dist, q = {}, {(): 0}, collections.deque([()])
    while q:
        T = q.popleft()
        out = []
        for r in range(3):
            n, cov = step(T, r)
            out.append((n, cov))
            if n != "H" and size(n) <= bound and n not in dist:
                dist[n] = dist[T] + 1
                q.append(n)
        succ[T] = out
    return succ, dist


def solve(succ, b):
    """Expected sum of b over an excursion from [] (until the chain is back at [] or leaves the bound)."""
    idx = {t: i for i, t in enumerate(succ)}
    src, dst = [], []
    for T, out in succ.items():
        for n, _ in out:
            if n != "H" and n in idx and n != ():
                src.append(idx[T])
                dst.append(idx[n])
    src, dst, n = np.array(src), np.array(dst), len(idx)
    p = np.zeros(n)
    while True:
        q = b + np.bincount(src, weights=p[dst] / 3, minlength=n)
        if np.allclose(q, p, rtol=1e-13, atol=0):
            return q[idx[()]]
        p = q


def main():
    bound = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    succ, dist = explore(bound)
    idx = {t: i for i, t in enumerate(succ)}
    one, bh, bu = np.ones(len(idx)), np.zeros(len(idx)), np.zeros(len(idx))
    halts, unc = [], []
    for T, out in succ.items():
        for r, (n, cov) in enumerate(out):
            if n == "H":
                bh[idx[T]] += 1 / 3
                halts.append((T, r))
            if not cov:
                bu[idx[T]] += 1 / 3
                unc.append((T, r))
    t, ph, pu = solve(succ, one), solve(succ, bh), solve(succ, bu)
    print(f"bound {bound}: {len(succ)} tails reachable from []; mean excursion {t:.5f} phases")
    print(f"halt:      {ph:.4e} per excursion, hazard {ph / t:.4e} per phase; fewest phases from [] "
          f"{min(dist[T] + 1 for T, r in halts)}; halting (tail, r): {sorted(halts)[:6]}")
    print(f"uncovered: {pu:.4e} per excursion, hazard {pu / t:.4e} per phase; fewest phases from [] "
          f"{min(dist[T] + 1 for T, r in unc)}; e.g. {sorted(unc, key=lambda x: dist[x[0]])[:3]}")


if __name__ == "__main__":
    main()
