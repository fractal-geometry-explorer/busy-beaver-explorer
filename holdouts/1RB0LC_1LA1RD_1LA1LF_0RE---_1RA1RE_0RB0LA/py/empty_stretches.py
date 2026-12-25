"""empty_stretches.py : stretches of empty tokens (0) in the runs from blank tape (groups.py) and behind single walls.

    python3 empty_stretches.py            about 2 minutes
    python3 empty_stretches.py 60000      about 3 minutes

1. After every visit of the head to a group, the longest stretch of empty tokens near the walls, for every 5,000 tokens taken (3: three or fewer).  New stretches come up only there.
2. One and two walls sent over rows p r r r r r r and p r ... r (12 times), r up to 4 tokens and p up to 2, all of them up to 3: the longest stretch they
   leave behind, and whether it grows with the row.
"""
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import product

from groups import STARTS, Tape, shown, split
from right_end import trip
from trip_rules import N0, U

NEAR = 14                           # tokens looked at in front of the walls and behind them
BLOCK = 5000
CLEAN = [2] * 14                    # tokens behind the row


def longest(row):
    best = now = 0
    for x in row:
        now = now + 1 if x == 0 else 0
        best = max(best, now)
    return best


class Watched(Tape):
    def __init__(self, tokens):
        super().__init__(tokens)
        self.taken, self.found = 0, Counter()

    def visit(self, i, times):
        g = self.groups[i]
        while times and i < len(self.groups) and self.groups[i] is g:
            super().visit(i, 1)
            times -= 1
            row = self.groups[i - 1].tokens[-NEAR:]
            if i < len(self.groups) and self.groups[i] is g:
                row = row + g.walls + g.tokens[:NEAR]
            if row.count(0) > 3:
                block = self.taken // BLOCK
                self.found[block] = max(self.found[block], longest(row))
        if times:
            self.groups[i - 1].owed += times


def run(job):
    name, n = job
    j, row, _, _ = STARTS[name]
    tape = Watched(row[:-1])
    for tape.taken in range(n):
        j, _ = tape.step(j)
    return name, tape.found


def left(walls, word):
    """the tokens that the walls leave behind on their way over the word"""
    row, out = list(walls) + list(word), []
    for k in range(3 * len(word) + 20):
        row, _ = shown(trip, tuple(row + CLEAN))
        gone, walls, rest = split(row)
        out += gone
        while rest and rest[-1] == CLEAN[0]:
            rest.pop()
        row = walls + rest
        if not walls or not rest and k > len(word):
            break
    return out


def rows(repeat):
    count, best, growing = 0, 0, 0
    for walls in ([N0], [U], [N0, U], [U, U]):
        for front in (f for k in range(3) for f in product(range(4), repeat=k)):
            a, b = (longest(left(walls, front + repeat * times)) for times in (6, 12))
            count, best, growing = count + 2, max(best, a, b), growing + (b > a + 1)
    return count, best, growing


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 12000
    with ProcessPoolExecutor() as pool:
        for name, found in pool.map(run, [(name, n) for name in STARTS]):
            print(f'{name}: {n} tokens taken; longest stretch for every {BLOCK} of them:', *(max(found[k], 3) for k in range((n - 1) // BLOCK + 1)))
        repeats = [r for k in range(1, 5) for r in product(range(4), repeat=k)]
        counts, bests, growing = zip(*pool.map(rows, repeats, chunksize=2))
    print(f'{sum(counts)} rows with one or two walls: at most {max(bests)} empty tokens in a row; longer with the longer row: {sum(growing)}')


if __name__ == '__main__':
    sys.setrecursionlimit(20000)
    main()
