"""Test atm.step against the machine: random stop configurations (stacks of up to 3 short runs, 1 to 4 blocks of 1
to 14 cells), one move of the arithmetic machine against the exact simulator run to the next stop point: left part,
blocks and step count.  Prints, per kind of move, how many agreed, and how many random states were outside the
domain.

With a fourth argument 0 the runs below the top may be empty (the short-run rules); with end3 the states are
openings whose sweep crosses every block and ends on a last block of 3 behind short blocks.

usage: atmtest.py <machine> [seed] [trials] [0|end3]"""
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
    end3 = sys.argv[4:] == ['end3']
    low = 0 if end3 else int(sys.argv[4]) if len(sys.argv) > 4 else 1
    for _ in range(int(sys.argv[3]) if len(sys.argv) > 3 else 30000):
        depth = random.randint(0, 3 if low else 4)
        S = [[random.randint(low, 7 if low else 5), 'B' if d == 0 else random.choice('MS')] for d in range(depth)]
        frame = depth > 0 and random.random() < 0.5
        if frame and random.random() < 0.5:
            S[-1][0] = random.randint(0, 2)
        B = [random.randint(1, 14) for _ in range(random.randint(1, 4))]
        if end3:        # an opening whose sweep ends on a last block of 3 behind short blocks
            frame = False
            B = [random.choice([1, 3, 5, 7, 9])] + [random.choice([2, 4, 6, 8]) for _ in range(random.randint(0, 2))] + [3]
        S0 = [list(x) for x in S]; B0 = list(B)
        got = machine_next(m, atm.cells(S, frame), B)
        try:
            kind, fr, st = atm.step(S, frame, B, P)
        except atm.Degenerate:
            res['outside the domain'] += 1
            continue
        mine = atm.cells(S, fr)
        while mine and mine[0] == 0:        # an empty bottom run under a mark: blank cells
            mine.pop(0)
        ok = (mine, B, st) == got
        res[(kind, 'agrees' if ok else 'DIFFERS')] += 1
        if not ok:
            bad.append((S0, frame, B0, got, (mine, B, st)))
    for k in sorted(res, key=str):
        print(k, res[k])
    for b in bad[:10]:
        print('DIFFERS', b)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
