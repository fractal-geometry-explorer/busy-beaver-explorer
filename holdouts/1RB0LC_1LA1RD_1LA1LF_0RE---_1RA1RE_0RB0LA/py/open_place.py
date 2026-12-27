"""open_place.py : how much of the open place the rules of lean/OpenPlace.lean cover in the runs from blank tape (groups.py).

    python3 open_place.py           about 15 seconds
    python3 open_place.py 40000     about 90 seconds

The open place is N 0 alone in front of an empty token and one that is not empty, and N 0 U where TwoWalls.lean has no move.
1. The rules are compared with the program for all small tokens.
2. For all groups of the two runs, however they began: how often one wall or N 0 U comes to the open place, by the rule that applies there.
"""
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import product

from groups import STARTS, Tape, shown
from group_meetings import show
from right_end import trip

U = 'U', 0
ONE, PAIR = (('N', 0),), (('N', 0), U)
REST = 5, 5, 5                      # tokens behind the ones a rule needs, in the comparison
SIZE, REACH = 5, 5                  # tokens below SIZE are compared; no rule looks at more than REACH


def is_open(walls, l):
    """IndexError if this takes more tokens than there are"""
    if walls == ONE:
        return l[0] == 0 and l[1] > 0
    return walls == PAIR and l[0] == 0 and (l[1] > 0 or l[2] == 0)


def rule(walls, l):
    """name, visits, what is left, the walls after it, tokens used, tokens put back; None if there is no rule, IndexError if it takes more tokens"""
    second = l[1]
    if walls == PAIR:
        return ('0 1 u+1', 2, [3, 0, 0], (('N', l[2] - 1),), 3, []) if second == 1 and l[2] else None
    if second == 1:
        if l[2] == 0:
            return ('0 1 0 u+1, gone', 3, [2, 1, 0, 0, 0], (), 4, [l[3] - 1]) if l[3] else ('0 1 0 0 v', 3, [2, 0, 0, 0, 0], (('N', l[4]),), 5, [])
        if l[2] == 1 and l[3]:
            return '0 1 1 u+1', 2, [2, 2], ONE, 4, [0, l[3] - 1]
        if l[2] == 2 and l[3]:
            return '0 1 2 u+1', 3, [2, 3, 0, 0], (('N', l[3] - 1),), 4, []
        return None
    if second == 2 and l[3]:
        return '0 2 w u+1', 2, [3, 0, 0], (('N', l[2]), U), 4, [l[3] - 1]
    if second == 2 and l[2]:
        return '0 2 w+1 0 v', 2, [3, 0, 0], (('N', l[2]), ('N', l[4])), 5, []
    if second % 2 and l[2] == 0:
        k = second // 2
        return ('0 2k+1 0 u+k+1, k > 0', 3, [second + 1, 1, 0, 0, 0], (U,) * k, 4, [l[3] - k - 1]) if l[3] > k else None
    if second % 2 == 0 and l[2]:
        return '0 2k+2 w+1, k > 0', 2, None, None, 3, []
    return None


def compare():
    """number of rows compared; the walls that `even_token` makes from the rest are not compared here"""
    good = 0
    for walls in ONE, PAIR:
        for l in product(range(SIZE), repeat=REACH):
            got = rule(walls, l) if is_open(walls, l) else None
            if not got or got[2] is None:
                continue
            _, visits, out, new, used, back = got
            row = walls + l[:used] + REST
            for _ in range(visits):
                row = tuple(shown(trip, row)[0])
            if row != tuple(out) + new + tuple(back) + REST:
                sys.exit(f'WRONG: {show(walls + l)}')
            good += 1
    return good


class Watched(Tape):
    def __init__(self, tokens):
        super().__init__(tokens)
        self.found, self.without = {ONE: Counter(), PAIR: Counter()}, Counter()

    def visit(self, i, times):
        g = self.groups[i]
        while times and i < len(self.groups) and self.groups[i] is g:
            if not g.end and tuple(g.walls) in self.found:
                self.look(i)
            super().visit(i, 1)
            times -= 1
        if times:
            self.groups[i - 1].owed += times

    def look(self, i):
        g = self.groups[i]
        walls = tuple(g.walls)
        while True:
            try:
                if is_open(walls, g.tokens):
                    got = rule(walls, g.tokens)
                    self.found[walls][got[0] if got else 'no rule'] += 1
                    if not got:
                        self.without[f'{show(walls)} | {show(g.tokens[:4])}'] += 1
                return
            except IndexError:
                if g.owed == 0 and i + 1 < len(self.groups):
                    self.found[walls]['another group or the end of the tape is too near'] += 1
                    return
                self.more(i)
                if g.end:
                    self.found[walls]['another group or the end of the tape is too near'] += 1
                    return


def run(job):
    name, n = job
    j, row, _, _ = STARTS[name]
    tape = Watched(row[:-1])
    for _ in range(n):
        j, _ = tape.step(j)
    return name, tape


def line(counts):
    return '; '.join(f'{x}: {c}' for x, c in counts.most_common())


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 12000
    print(f'{compare()} rows of small tokens: the rules are right')
    with ProcessPoolExecutor() as pool:
        for name, tape in pool.map(run, [(name, n) for name in STARTS]):
            print(f'{name}: {n} tokens taken')
            for walls, counts in tape.found.items():
                print(f'  {show(walls)}, {counts.total()} times:', line(counts))
            print('  no rule:', line(tape.without))


if __name__ == '__main__':
    sys.setrecursionlimit(20000)
    main()
