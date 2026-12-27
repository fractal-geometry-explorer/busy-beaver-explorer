"""pairs_of_walls.py : what becomes of two walls sent together in the runs from blank tape (groups.py, lean/TwoWalls.lean).

    python3 pairs_of_walls.py           about 15 seconds
    python3 pairs_of_walls.py 40000     about 90 seconds

A pair is followed until it is one wall, meets another group, comes to the right end of the tape, or stands in front of tokens that the moves
`Move2` of TwoWalls.lean do not cover.  Every visit before that is compared with the moves.
Counted: the moves, how each pair ends, and the most empty tokens in a row that a pair leaves.
"""
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor

from group_meetings import show
from groups import STARTS, Tape

U = 'U', 0
REACH = 6                           # tokens in front that are looked at


def move(walls, l):
    """the move of TwoWalls.lean in front of the tokens l: name, what the first visit leaves, the walls after it, how many tokens are used, the tokens put back;
    None if there is none, IndexError if it takes more tokens"""
    if walls == (U, U):
        out = [l[0], l[1] + 2]
        if l[2] > 1:
            return 'full', out, (U, U), 3, [l[2] - 2]
        if l[4]:
            return ('oneFull' if l[2] else 'emptyFull'), out, (('N', l[3] + l[2]), U), 5, [l[4] - 1]
        if l[2] or l[3]:
            return ('oneEmpty' if l[2] else 'emptyEmpty'), out, (('N', l[3] + l[2]), ('N', l[5])), 6, []
        return 'merge', out, (('G', l[5]),), 6, []
    (left, w), right = walls
    if left != 'N':
        return None
    out = [0, w]
    if right == U:
        if l[0]:
            return 'take', out, (U, U), 1, [l[0] - 1]
        if w and l[2]:
            return 'lateFull', out, (('N', l[1] + 1), U), 3, [l[2] - 1]
        if w:
            return 'lateEmpty', out, (('N', l[1] + 1), ('N', l[3])), 4, []
        if l[1] == 0 and l[2]:
            return 'lose', [2], (('N', 0),), 3, [0, l[2] - 1]
        return None
    if right[0] != 'N' or not w:
        return None
    if l[0]:
        return 'apartFull', out, (right, U), 1, [l[0] - 1]
    if right[1]:
        return 'apartEmpty', out, (right, ('N', l[1])), 2, []
    return 'apartMerge', out, (('G', l[1]),), 2, []


class Watched(Tape):
    def __init__(self, tokens):
        super().__init__(tokens)
        self.pairs, self.wrong, self.longest = 0, 0, 0
        self.moves, self.ends, self.stuck = Counter(), Counter(), Counter()

    def send(self, j):
        super().send(j)
        g = self.groups[1]
        g.pair = j == 2 and not g.end
        if g.pair:
            self.pairs += 1
            g.gap = 0
            if len(g.walls) != 2:
                self.finish(g, 'one wall at once' if len(g.walls) == 1 else 'something else at once')

    def finish(self, g, how):
        g.pair = False
        self.ends[how] += 1

    def more(self, i):
        g = self.groups[i]
        h = self.groups[i + 1] if i + 1 < len(self.groups) else None
        meets = i and h and not g.owed and not h.end        # as in Tape.more: no visit is owed, so the next group is right there
        done = super().more(i)
        if meets:
            for x in g, h:
                if getattr(x, 'pair', False):
                    self.finish(x, 'meets another group')
        return done

    def visit(self, i, times):
        g = self.groups[i]
        while times and i < len(self.groups) and self.groups[i] is g:
            if getattr(g, 'pair', False):
                self.follow(i)
            else:
                super().visit(i, 1)
            times -= 1
        if times:
            self.groups[i - 1].owed += times

    def follow(self, i):
        g, before = self.groups[i], self.groups[i - 1]
        should = None
        while g.pair:
            if g.end:
                self.finish(g, 'comes to the right end')
                break
            try:
                should = move(tuple(g.walls), g.tokens)
                break
            except IndexError:
                self.more(i)
        walls, front, there = tuple(g.walls), g.tokens[:REACH], len(before.tokens)
        if g.pair and not should:
            self.stuck[f'{show(walls)} | {show(front[:3])}'] += 1
            self.finish(g, 'in front of tokens without a move')
        super().visit(i, 1)
        if not should or not g.pair:    # the program joins two groups with fewer than three tokens between them, even if the move needs no more
            return
        name, out, new, used, back = should
        self.moves[name] += 1
        left = before.tokens[there:]
        if left != out or tuple(g.walls) != new or g.tokens[:len(back) + max(len(front) - used, 0)] != back + front[used:]:
            self.wrong += 1
        for x in left:
            g.gap = 0 if x else g.gap + 1
            self.longest = max(self.longest, g.gap)
        if len(new) == 1:
            self.finish(g, 'one wall')


def run(job):
    name, n = job
    j, row, _, _ = STARTS[name]
    tape = Watched(row[:-1])
    for _ in range(n):
        j, _ = tape.step(j)
    return name, tape


def line(counts):
    return ', '.join(f'{x}: {c}' for x, c in counts.most_common())


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 12000
    good = True
    with ProcessPoolExecutor() as pool:
        for name, tape in pool.map(run, [(name, n) for name in STARTS]):
            good = good and not tape.wrong
            print(f'{name}: {n} tokens taken, {tape.pairs} pairs; {tape.moves.total()} visits by the moves, {tape.wrong} of them WRONG'
                  if tape.wrong else f'{name}: {n} tokens taken, {tape.pairs} pairs; {tape.moves.total()} visits by the moves, all right')
            print('  moves:', line(tape.moves))
            print('  ends:', line(tape.ends), f'; still on the way: {tape.pairs - tape.ends.total()}')
            print('  no move:', line(tape.stuck))
            print(f'  at most {tape.longest} empty tokens in a row')
    sys.exit(not good)


if __name__ == '__main__':
    sys.setrecursionlimit(20000)
    main()
