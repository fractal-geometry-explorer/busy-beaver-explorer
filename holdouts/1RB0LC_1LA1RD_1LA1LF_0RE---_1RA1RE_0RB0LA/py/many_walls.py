"""many_walls.py : how often one wall becomes several in the runs from blank tape (groups.py, lean/OneWall.lean).

    python3 many_walls.py           about 20 seconds
    python3 many_walls.py 40000     about 2 minutes

Groups of walls are told apart by how they began: one wall sent alone, two or more sent together, or groups that have met.
Groups that stand at the right end of the tape are not counted.
1. For each kind: the number of groups, the visits of the head by the number of walls that stand there after the visit, and how many groups ever have more walls than were sent into them.
2. For walls sent alone: the largest token that comes within reach, and each time one becomes more: the wall, the next two tokens in front of it, and what comes of it.
"""
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor

from group_meetings import show
from groups import STARTS, Tape
from trip_rules import token

REACH = 4                           # tokens in front of a wall that it can need for its next move
KINDS = 'alone', 'together', 'met'


def walls_in(group):
    """`U ?0` is one wall, and so is an odd piece alone"""
    return max(sum(not token(x) and x[0] != '?' for x in group.walls), 1)


class Watched(Tape):
    def __init__(self, tokens):
        super().__init__(tokens)
        self.visits_with = {kind: Counter() for kind in KINDS}
        self.number, self.above, self.largest = Counter(), Counter(), Counter()
        self.splits, self.then, self.peak = Counter(), Counter(), (0, 0)

    def begin(self, g):
        """groups can meet even while the walls are sent"""
        if not hasattr(g, 'kind'):
            g.kind, g.sent_in, g.above, g.largest, g.several = KINDS[g.sent > 1], g.sent, False, 0, None
            self.number[g.kind] += 1

    def send(self, j):
        super().send(j)
        self.begin(self.groups[1])

    def more(self, i):
        g = self.groups[i]
        h = self.groups[i + 1] if i + 1 < len(self.groups) else None
        meets = i and h and not g.owed and not h.end        # as in Tape.more: no visit is owed, so the next group is right there
        done = super().more(i)
        if meets:
            self.begin(g)
            self.begin(h)
            g.kind, g.sent_in, g.above = 'met', g.sent_in + h.sent_in, False
            self.number['met'] += 1
            if h.several:
                self.then['met another group'] += 1
        return done

    def visit(self, i, times):
        g = self.groups[i]
        while times and i < len(self.groups) and self.groups[i] is g:
            wall, front, alone = tuple(g.walls), g.tokens[:REACH], g.kind == 'alone' and not g.end
            if alone:
                g.largest = max([g.largest] + front)
            super().visit(i, 1)
            times -= 1
            here = i < len(self.groups) and self.groups[i] is g
            walls = walls_in(g) if here else 0
            if here and not g.end:
                self.visits_with[g.kind][walls] += 1
                self.peak = max(self.peak, (walls, g.sent_in))
                if walls > g.sent_in and not g.above:
                    g.above = True
                    self.above[g.kind] += 1
            if alone:
                stays = here and not g.end and g.kind == 'alone'
                if stays and walls > 1 and g.several is None:
                    g.several = f'{show(wall)} | ' + (show(front[:2]) if len(front) > 1 else 'not there yet')
                    self.splits[g.several] += 1
                elif g.several and not (stays and walls > 1):
                    self.then['gone' if not here else 'at the right end' if g.end else 'met another group' if g.kind == 'met' else 'one wall again'] += 1
                    g.several = None
                if not stays:
                    self.largest[g.largest] += 1
        if times:
            self.groups[i - 1].owed += times


def line(counts):
    return ', '.join(f'{x}: {c}' for x, c in sorted(counts.items()))


def run(job):
    name, n = job
    j, row, _, _ = STARTS[name]
    tape = Watched(row[:-1])
    for _ in range(n):
        j, _ = tape.step(j)
    return name, tape


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 12000
    with ProcessPoolExecutor() as pool:
        for name, tape in pool.map(run, [(name, n) for name in STARTS]):
            print(f'{name}: {n} tokens taken')
            for kind in KINDS:
                counts = tape.visits_with[kind]
                print(f'  {kind}: {tape.number[kind]} groups, {tape.above[kind]} of them at some time with more walls than were sent; visits with one wall {counts[1]}, '
                      f'two {counts[2]}, more {sum(c for w, c in counts.items() if w > 2)}; at most {max(counts)} walls')
            print('  most walls in a group: {}, where {} were sent'.format(*tape.peak))
            print('  walls sent alone, by the largest token in reach:', line(tape.largest))
            print(f'  one wall becomes more, {sum(tape.splits.values())} times:', line(tape.splits))
            print('  and then:', line(tape.then))


if __name__ == '__main__':
    sys.setrecursionlimit(20000)
    main()
