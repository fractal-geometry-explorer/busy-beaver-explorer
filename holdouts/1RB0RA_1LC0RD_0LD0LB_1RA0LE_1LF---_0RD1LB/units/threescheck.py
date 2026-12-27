#!/usr/bin/env python3
"""Check of threes.cpp and tworhythms.cpp with the plain machine: random rhythms go into threes on a real tape; it must
halt exactly at the trip where the forms of the closure (grouplean.step, exact lengths) halt, and threes.cpp never
allows a halt before the 18th trip.  Rhythms from a list (lines: RHYTHM and a group like 2u 14 0v 12 3u) must halt.

usage: python3 threescheck.py N [LIST]
"""
import random
import sys

TM = {}
for s, w in zip('ABCDEF', '1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB'.split('_')):
    for r in (0, 1):
        t = w[3 * r:3 * r + 3]
        TM[s, r] = None if t == '---' else (int(t[0]), 1 if t[1] == 'R' else -1, t[2])
FREE = 400                                          # free cells on both sides


def tape(group):
    """The gaps count from cut to cut: the last cell of a unit, the free cells, the first cell of the next one."""
    cells = [i % 2 for i in range(FREE)][::-1]
    if cells[-1]: cells = [1] + cells[:-1]
    for i, x in enumerate(group.split()):
        if i % 2: cells += [1 - k % 2 for k in range(int(x) - 2)]
        else: cells += [1, 1, 1] + [0, 1] * int(x[:-1]) + [0] * (4 if x[-1] == 'v' else 2)
    return cells + [1 - k % 2 for k in range(FREE)]


def halts(group, q, word):
    """Number of trips until the halt, or None.  `q` is the phase of the first trip."""
    cells, n = tape(group), 0
    for c in '0' + word:
        q = (q + int(c)) % 4
        assert cells[0] == 1 - q % 2
        x, s = 0, 'AABD'[q]
        n += 1
        while x >= 0:
            if x == len(cells):                     # the row behind sends the head back
                x, s = x - 1, 'C' if cells[-1] else 'B'
                continue
            a = TM[s, cells[x]]
            if a is None: return n
            cells[x] = a[0]
            x += a[1]
            s = a[2]
    return None


if __name__ == '__main__':
    n = int(sys.argv[1])
    random.seed(1)
    first = [halts('%d%s %d %d%s %d %d%s' % (random.randrange(7), random.choice('uv'), random.randrange(12, 19, 2),
                                            random.randrange(7), random.choice('uv'), random.randrange(12, 19, 2),
                                            random.randrange(7), random.choice('uv')),
                   random.choice((1, 3)) if tape('0u')[0] == 0 else random.choice((0, 2)),
                   ''.join(random.choice('02') for _ in range(59))) for _ in range(n)]
    h = [x for x in first if x]
    print(n, 'random threes, 60 trips with a random rhythm:', len(h), 'halt, the first at trip', min(h, default=None))
    if len(sys.argv) > 2:
        lines = [l.strip().split(' ', 1) for l in open(sys.argv[2])]
        good = 0
        for w, g in random.sample(lines, min(n, len(lines))):
            q = 0 if tape(g)[0] else 1
            good += len(w) + 1 in (halts(g, q, w), halts(g, q + 2, w))
        print(min(n, len(lines)), 'listed rhythms:', good, 'halt at their last trip')
