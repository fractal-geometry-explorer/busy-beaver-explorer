"""groups.py : the walk of the left end with bad meetings, for the whole run from blank tape.

    python3 groups.py               about 6 seconds
    python3 groups.py 20000         that many tokens taken in each run
    ./walk A 3e9 all > numbers; python3 groups.py A numbers     compare with the numbers of a plain run (c/walk.cpp), a few seconds

The program of round_walk.py stops at the first bad meeting.  This one goes on.  The tape is a list of groups of walls with settled tokens
between them.  A visit of the head reaches a group only through the tokens in front of it, so each group can be worked out by itself:
it owes the rest of the tape the visits that it has passed on, and in a bad meeting it passes on fewer than it gets.  Only when the
tokens behind a group run out are the visits it owes done.  If the next group is right there, the two go on as one; if
it is the end of the tape, the group goes on together with the end.  Nothing is approximated.
1. The numbers and tokens of the left end are compared with the map of queue_map.py.
2. Counted: groups that are sent, and what happens to them.
"""
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache

from queue_map import STARTS
from right_end import front, pieces, text, trip
from trip_rules import Unknown, token
from walk_rule import SKIP, on_the_map

MARK = 9                            # a token that does not occur; behind it one more token shows that a visit came through
FEW, SHOWN = 3, (8, 30)             # tokens behind a group: too few to go on alone, as many as it is shown
ODD = 100                           # cells of an odd piece


def cut(cells):
    """the pieces of a row; an odd piece ends where the rest can be read as pieces again"""
    row = pieces(cells)
    if row and not token(row[-1]) and row[-1][0] == '?':
        odd = row[-1][1]
        for i in range(1, min(len(odd), ODD)):
            rest = pieces(odd[i:])
            if token(rest[-1]) or rest[-1][0] != '?':
                return row[:-1] + [('?', odd[:i])] + rest
    return row


@lru_cache(1 << 18)
def shown(rule, row):
    """the row by this rule with a marked token behind it: the new row and the visits that came through, None if the mark is reached"""
    try:
        new = cut(text(rule(pieces(text(list(row) + [MARK, 0])))))
    except Unknown:
        return None
    if MARK not in new[:-1]:
        return None
    at = new.index(MARK)
    through = len(new) - at - 2
    return (new[:at], through) if new[at + 1:] == [1] * through + [0] else None


class Group:
    """walls, settled tokens behind them, and the visits owed to what stands behind these; `end`: the end of the tape is among the walls"""

    def __init__(self, walls, tokens, owed=0, end=False):
        self.walls, self.tokens, self.owed, self.end = walls, tokens, owed, end
        self.bad = False                # it has had a bad meeting
        self.ahead = self.behind = 0    # by how many tokens it has closed the distance to the group in front and to the one behind (group_gaps.py)
        self.closed = 0, 0              # the same, at the last visit
        self.shown = self.sent = 0      # tokens it was shown at the last visit; how many walls were sent together
        self.first = self.last = 0      # when its first and its last walls were sent, in visits of the head at the left end
        self.made_first = self.made_last = 0    # the same, in tokens left there: two for each visit, less those that were taken


def split(row):
    """tokens in front, walls, tokens behind"""
    a = next((i for i, x in enumerate(row) if not token(x)), len(row))
    if 0 < a < len(row) and row[a][0] == '?' and not row[a][1].startswith('010'):
        a -= 1                      # not a settled token: the head can not turn round behind it
    b = len(row)
    while b > a and token(row[b - 1]):
        b -= 1
    return row[:a], row[a:b], row[b:]


class Tape:
    def __init__(self, tokens):
        self.groups = [Group([], list(tokens))]     # the first one is only the tokens at the left end
        self.count, self.visits = Counter(), 0
        self.made = 0
        self.meetings = []              # visits between the two groups, the walls behind, the tokens between, the walls in front, tokens in front of these;
                                        # tokens left at the left end between the two, tokens closed by the group behind and by the one in front, walls sent together in the one in front

    def more(self, i):
        """more tokens behind group i, or one group less; False if the group stands with the end already"""
        g = self.groups[i]
        if g.end:
            return False
        if i + 1 == len(self.groups):
            if g.owed:
                g.tokens += [1] * g.owed
                g.owed = 0
            elif i:
                g.walls += g.tokens + [0]
                g.tokens, g.end = [], True
                self.count['at the end alone, ' + ('after a bad meeting' if g.bad else 'no bad meeting before')] += 1
            else:
                return False
            return True
        if g.owed:
            owed, g.owed = g.owed, 0
            self.visit(i + 1, owed)
            return True
        if i == 0:
            return False
        h = self.groups.pop(i + 1)
        self.count['meets the end while a group is still there' if h.end else 'meets another group on the way'] += 1
        if not h.end:
            self.meetings.append((g.first - h.last, tuple(g.walls), tuple(g.tokens), tuple(h.walls), tuple(h.tokens),
                                  g.made_first - h.made_last, g.ahead, h.behind, h.sent))
        g.first, g.made_first, g.ahead = h.first, h.made_first, h.ahead
        g.walls += g.tokens + h.walls
        g.tokens, g.owed, g.end, g.bad = h.tokens, h.owed, h.end, g.bad or h.bad
        return True

    def seen(self, i, rule):
        """apply a rule to group i with the tokens behind it: the new row and the visits that came through"""
        g = self.groups[i]
        while not g.end:
            if len(g.tokens) >= FEW:
                for many in SHOWN:
                    got = shown(rule, tuple(g.walls + g.tokens[:many]))
                    if got:
                        g.shown = min(many, len(g.tokens))
                        g.tokens = g.tokens[many:]
                        return got
            self.more(i)
        return pieces(text(rule(pieces(text(g.walls))))), 0

    def visit(self, i, times):
        """so many visits to group i and all behind it; the tokens it leaves in front go to group i - 1"""
        g, before = self.groups[i], self.groups[i - 1]
        while times:
            row, through = self.seen(i, trip)
            times -= 1
            if g.end:
                if all(token(x) for x in row) and row[-1] == 0:
                    before.tokens += row[:-1]
                    before.owed = times
                    self.groups.pop(i)
                    return
                left, g.walls, behind = split(row)
                before.tokens += left
                g.walls += behind
                continue
            g.owed += through
            left, g.walls, behind = split(row)
            before.tokens += left
            g.tokens = behind + g.tokens
            g.closed = g.shown - len(behind) - 2 * through, 2 - len(left)
            g.ahead += g.closed[0]
            g.behind += g.closed[1]
            g.bad = g.bad or any(not token(x) and x[0] in 'GHJ?' for x in g.walls)
            if not g.walls:
                before.tokens += g.tokens
                before.owed = g.owed + times
                self.groups.pop(i)
                if i < len(self.groups):        # the group in front takes over its part of the distance
                    self.groups[i].behind += g.ahead + g.behind + 2 * g.sent + g.made_last - g.made_first
                self.count['gone on the way'] += 1
                return

    def take(self):
        """the first token, by a visit"""
        first = self.groups[0]
        self.visits += 1
        self.made += 1                  # two are left, one is taken
        first.owed += 1
        while not first.tokens:
            self.more(0)
        return first.tokens.pop(0)

    def send(self, j):
        """j walls together into the tokens at the left end"""
        first = self.groups[0]
        g = Group([], first.tokens, first.owed)
        self.groups[0] = Group([], [])
        self.groups.insert(1, g)
        g.first = g.last = self.visits
        g.made_first = g.made_last = self.made
        g.sent = j
        self.visits += j
        self.made += 2 * j
        self.count['one wall' if j == 1 else 'two walls' if j == 2 else 'three or more'] += 1
        for _ in range(j):
            row, through = self.seen(1, front)
            if g.end:
                g.walls = row
                continue
            g.owed += through
            g.tokens = row + g.tokens
            a, walls, behind = split(row)
            g.walls, g.tokens = a + walls, g.tokens[len(row) - len(behind):]
        left, g.walls, behind = split(g.walls)
        self.groups[0].tokens += left
        if g.end:
            g.walls += behind
        else:
            g.tokens = behind + g.tokens

    def step(self, j):
        """one step of the walk: the new number and the token taken"""
        z = self.take()
        if j:
            self.send(j)
        if j or z:
            self.visits += 2
            self.made += 4
            self.groups[0].owed += 2
            return j + z - 1, z
        return self.take(), z


def run(job):
    name, n = job
    j, row, _, _ = STARTS[name]
    tape, steps = Tape(row[:-1]), []
    while len(steps) < n:
        skip = j
        new, z = tape.step(j)
        steps.append((j, z))
        if skip == z == 0:
            steps.append((SKIP, new))
        j = new
    return name, steps, tape


def check(job):
    name, n = job
    j, row, _, _ = STARTS[name]
    return on_the_map(j, row, n)


def plain(state, path):
    """the numbers of a plain run; what c/walk.cpp counts before the row is one of tokens is skipped"""
    with open(path) as f:
        there = [int(x) for x in f]
    j, row, _, _ = STARTS[f'{state} from blank tape']
    tape, here = Tape(row[:-1]), [j]
    while len(here) < len(there):
        j, _ = tape.step(j)
        here.append(j)
    good = any(there[k:] == here[:len(there) - k] for k in range(3))
    print(f'{state}: {len(there)} numbers of the plain run: {"the same" if good else "WRONG"}')
    sys.exit(not good)


def main():
    if len(sys.argv) == 3:
        plain(*sys.argv[1:])
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 6000
    ok = True
    with ProcessPoolExecutor() as pool:
        runs = pool.map(run, [(name, n) for name in STARTS])
        maps = pool.map(check, [(name, 400) for name in STARTS])
        for (name, steps, tape), other in zip(runs, maps):
            good = steps[:len(other)] == other
            ok = ok and good
            print(f'{name}: {len(steps)} tokens taken; the first {len(other)} compared with the map: {"right" if good else "WRONG"}')
            for what, times in tape.count.most_common():
                print(f'  {what}: {times}')
    sys.exit(not ok)


if __name__ == '__main__':
    sys.setrecursionlimit(20000)
    main()
