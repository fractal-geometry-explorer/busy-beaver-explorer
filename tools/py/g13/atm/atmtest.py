"""Test atm.step against the machine: random stop configurations (stacks of up to 3 short runs, 1 to 4 blocks of 1
to 14 cells), one move of the arithmetic machine against the exact simulator run to the next stop point: left part,
blocks and step count.  Prints, per kind of move, how many agreed, and how many random states were outside the
domain.

usage: atmtest.py <machine> [seed] [trials]"""
import collections
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import atm                      # noqa: E402
from rsim import Sim, E         # noqa: E402


def machine_next(m, Lc, B):
    s = Sim(m, batch=False); s.st = E
    for c in Lc:
        s.lpush(c)
    for b in reversed(B):
        s.R.append([1, b]); s.R.append([0, 1])
    first = True
    while not s.halted and s.steps < 10**6:
        if s.is_stop() and not first:
            return s.cells()[0], s.blocks(), s.steps
        first = False; s.step()
    return 'HALT', None, s.steps


def main():
    m = sys.argv[1]; P = atm.MACHINES[m]
    random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    res = collections.Counter(); bad = []
    for _ in range(int(sys.argv[3]) if len(sys.argv) > 3 else 30000):
        depth = random.randint(0, 3)
        S = [[random.randint(1, 7), 'B' if d == 0 else random.choice('MS')] for d in range(depth)]
        frame = depth > 0 and random.random() < 0.5
        if frame and random.random() < 0.5:
            S[-1][0] = random.randint(0, 2)
        B = [random.randint(1, 14) for _ in range(random.randint(1, 4))]
        S0 = [list(x) for x in S]; B0 = list(B)
        got = machine_next(m, atm.cells(S, frame), B)
        try:
            kind, fr, st = atm.step(S, frame, B, P)
        except atm.Degenerate:
            res['outside the domain'] += 1
            continue
        ok = (atm.cells(S, fr), B, st) == got
        res[(kind, 'agrees' if ok else 'DIFFERS')] += 1
        if not ok:
            bad.append((S0, frame, B0, got, (atm.cells(S, fr), B, st)))
    for k in sorted(res, key=str):
        print(k, res[k])
    for b in bad[:10]:
        print('DIFFERS', b)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
