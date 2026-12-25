"""longer_gap.py : do the rounds of the run have the form that lean/LongerGap.lean asks for?

    python3 longer_gap.py           rounds 2 and 3, about 15 seconds
    python3 longer_gap.py 4         rounds 2 to 4, about 2 minutes

A round starts where a long rest ends: a word W and a stretch of tokens 1 up to the right end.  The run from state A has 25 * 5^k tokens more
there than the run from state B (that is, b = 66 and 41 in X(0, M, b)).
1. `Work`: W and the first tokens of the stretch, and behind them a tape of which nothing is seen.  It gets the visits that come through,
   and a wall is given to it only if it stands there as one of the gears of LongerGap.lean.  With that alone the left end must take the same steps
   as in the run, and when all walls are gone there must be tokens 1 only, with the number 0.
2. A little after the start of the round, when the last walls of the round before have left the right end in the run from state B too, both
   runs have the same number and the same word in front of the stretch.
"""
import copy
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor

from groups import SHOWN, STARTS, Tape, shown
from right_end import pieces, text, trip
from trip_rules import U, token

sys.setrecursionlimit(20000)
ROUNDS = {2: (872, 560), 3: (3975, 2413), 4: (19086, 11274)}      # tokens taken when the rest ends, for A and B
CUT = {2: 400, 3: 1500, 4: 1500}                                  # tokens of the stretch that are seen
LATER, LEAVE = 100, 10                                            # tokens taken until B has settled; steps between two looks for walls
# what it writes at each visit (0 is `1 1`, 1 is `0 2`): name, walls, token behind them, what it writes afterwards
GEARS = {0: [('away', [U], [0], 1)], 1: [('back', [U], [1], 0), ('two', [U, U], [0], 1), ('ahead', [('N', 2)], [], 1)]}


class Work(Tape):
    def __init__(self, tokens):
        super().__init__(tokens)
        self.writes, self.gears = 0, Counter()

    def more(self, i):
        g = self.groups[i]
        if i + 1 < len(self.groups):
            return super().more(i)
        if g.owed:
            g.owed = 0                  # visits to the unseen tape
            return True
        assert i, 'the left end has come to the unseen tape'
        tokens = list(g.tokens)
        if self.writes == 0 and len(tokens) > 1 and tokens[-1] == 1:
            tokens.pop()
        for name, walls, behind, writes in GEARS[self.writes]:
            if tokens == behind and g.walls[-len(walls):] == walls:
                self.gears[name] += 1
                self.writes = writes
                row = g.walls[:-len(walls)]
                k = len(row)
                while k and token(row[k - 1]):
                    k -= 1
                g.walls, g.tokens = row[:k], row[k:]
                return True
        raise AssertionError(f'no gear: {g.walls[-5:]} {g.tokens}')

    def seen(self, i, rule):
        g = self.groups[i]
        while True:
            if i + 1 == len(self.groups) and rule is trip and not g.walls:
                return [], 0            # the visit goes to the unseen tape
            for many in SHOWN if g.tokens else ():
                got = shown(rule, tuple(g.walls + g.tokens[:many]))
                if got:
                    g.shown, g.tokens = min(many, len(g.tokens)), g.tokens[many:]
                    return got
            self.more(i)


def settle(tape):
    """the whole row, with all visits done that are owed"""
    tape, i = copy.deepcopy(tape), 0
    while i < len(tape.groups):
        g = tape.groups[i]
        if g.owed and i + 1 < len(tape.groups):
            owed, g.owed = g.owed, 0
            tape.visit(i + 1, owed)
            continue
        g.tokens += [1] * g.owed
        i += 1
    row = [x for g in tape.groups for x in g.walls + g.tokens]
    return row if tape.groups[-1].end else row + [0]


def word(row):
    """the word and the length of the stretch"""
    k = len(row) - 1
    while row[k - 1] == 1:
        k -= 1
    assert row[-1] == 0
    return row[:k], len(row) - 1 - k


def follow(state, places):
    """the steps of the run, and the number and the tape at these places"""
    j, row, _, _ = STARTS[f'{state} from blank tape']
    tape, steps, there = Tape(row[:-1]), [], {}
    for n in range(max(places) + 1):
        if n in places:
            there[n] = j, pieces(text(settle(tape)))
        new, z = tape.step(j)
        steps.append((j, z))
        j = new
    return steps, there


def main():
    last = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    rounds = [k for k in ROUNDS if k <= last]
    ends = {2: 1855, 3: 8507, 4: 40643}         # where the next long rest of A starts
    with ProcessPoolExecutor() as pool:
        runs = [pool.submit(follow, 'A', [ROUNDS[k][0] + i for k in rounds for i in (0, LATER)] + [ends[last]]),
                pool.submit(follow, 'B', [ROUNDS[k][1] + LATER for k in rounds])]
        (steps, there), (_, other) = (x.result() for x in runs)
    for k in rounds:
        start = ROUNDS[k][0]
        j, row = there[start]
        w, stretch = word(row)
        assert all(token(x) for x in w)
        tape, n = Work(w + [1] * CUT[k]), start
        while n < ends[k]:
            new, z = tape.step(j)
            assert (j, z) == steps[n], f'round {k}: another step at token {n}'
            j, n = new, n + 1
        while True:                             # the rest has begun: wait until the last wall has gone to the unseen tape
            done = all_done(tape)
            if not any(g.walls for g in done.groups):
                break
            for _ in range(LEAVE):
                j, z = tape.step(j)
                assert (j, z) == (0, 1)
                n += 1
        row = [x for g in done.groups for x in g.tokens]
        assert j == 0 and done.writes == 0 and row and set(row) == {1}
        print(f'round {k}: {len(w)} tokens and {stretch} in the stretch, {ends[k] - start} steps as in the run; '
              f'gears: {dict(done.gears)}; then only tokens 1, {len(row)} of them, at token {n}')
        (ja, a), (jb, b) = there[start + LATER], other[ROUNDS[k][1] + LATER]
        a, b = word(a), word(b)
        assert ja == jb and a[0] == b[0]
        print(f'   {LATER} tokens later: the same number and word in both runs, stretches {a[1]} and {b[1]}, {a[1] - b[1]} more')
        assert a[1] - b[1] == 125 * 5 ** (k - 1)


def all_done(work):
    """all visits done that are owed"""
    work, i = copy.deepcopy(work), 0
    while i < len(work.groups):
        if work.groups[i].owed:
            work.more(i)
        else:
            i += 1
    return work


if __name__ == '__main__':
    main()
