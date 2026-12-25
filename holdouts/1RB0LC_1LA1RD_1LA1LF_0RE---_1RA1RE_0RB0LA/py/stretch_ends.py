"""stretch_ends.py : how the stretches of four or more empty tokens go away in the runs from blank tape (lean/StretchGone.lean, groups.py).

    python3 stretch_ends.py           about 15 seconds
    python3 stretch_ends.py 40000     about 80 seconds

1. Each wall form in front of 4 to 40 empty tokens: what it leaves is what lean/StretchGone.lean says.
2. In the runs: each time the front wall of a group comes to stand right in front of four or more empty tokens, its form, the length of the stretch, and what is left of it
   when no four of them stand in front of the group any more: the longest stretch among the tokens and walls that have taken its place.
   A stretch at the right end is not counted, since the end of the tape is among the walls there.
"""
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor

from empty_stretches import longest
from groups import STARTS, Tape, shown
from right_end import trip
from trip_rules import H, N0, U

LONG = 4
ARRIVAL = {U: ([0, 1], 4), N0: ([], 0), ('N', 3): ([0, 3], 2), ('G', 0): ([0, 0], 0), ('G', 3): ([0, 0, 0, 3], 2), ('J', 3): ([3, 0, 0, 0], 1)}


def rule_holds():
    for n in range(LONG, 41):
        for wall, (left, taken) in ARRIVAL.items():
            pieces, rest = divmod(n - taken, 3)
            goal, row = left + [1, 0, 0] * pieces + [N0] + [0] * rest, [wall] + [0] * n
            for _ in range(2 * n):
                if row == goal:
                    break
                row = list(shown(trip, tuple(row))[0])
            if row != goal:
                return False
        if shown(trip, (H,) + (0,) * n) != ([0] * (n + 3), 0):
            return False
    return True


def ahead(tokens):
    return next((k for k, x in enumerate(tokens) if x), len(tokens))


class Watched(Tape):
    def __init__(self, tokens):
        super().__init__(tokens)
        self.ends = Counter()

    def visit(self, i, times):
        g = self.groups[i]
        while times and i < len(self.groups) and self.groups[i] is g:
            stretch = ahead(g.tokens)
            if not g.end and not hasattr(g, 'met') and stretch >= LONG:
                g.met = g.walls[-1], stretch, len(self.groups[i - 1].tokens), len(g.tokens) - stretch
            super().visit(i, 1)
            times -= 1
            here = i < len(self.groups) and self.groups[i] is g
            if hasattr(g, 'met') and (not here or g.end or ahead(g.tokens) < LONG):
                wall, stretch, start, behind = g.met
                del g.met
                front = self.groups[i - 1].tokens
                if not here:            # the group is gone: its tokens now stand behind those in front of it
                    row = front[start:len(front) - behind] if behind else front[start:]
                else:
                    row = front[start:] + g.walls + g.tokens[:LONG]
                self.ends[wall[0], stretch, 'gone' if not here else 'end' if g.end else 'goes on', longest(row)] += 1
        if times:
            self.groups[i - 1].owed += times


def run(job):
    name, n = job
    j, row, _, _ = STARTS[name]
    tape = Watched(row[:-1])
    for _ in range(n):
        j, _ = tape.step(j)
    return name, tape.ends


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 12000
    ok = rule_holds()
    print('each wall form in front of 4 to 40 empty tokens:', 'as in lean/StretchGone.lean' if ok else 'WRONG')
    with ProcessPoolExecutor() as pool:
        for name, ends in pool.map(run, [(name, n) for name in STARTS]):
            print(f'{name}: {n} tokens taken, {sum(ends.values())} times a wall comes to a stretch;',
                  'at most three in a row left by all but', sum(c for (_, _, _, left), c in ends.items() if left > 3))
            for (wall, stretch, how, left), times in sorted(ends.items()):
                print(f'  {times:3}  {wall}, {stretch} empty tokens, group {how}: at most {left} in a row left')
    sys.exit(not ok)


if __name__ == '__main__':
    sys.setrecursionlimit(20000)
    main()
