#!/usr/bin/env python3
"""The map `next` of lean/Walk.lean in Python, checked against the machine and used to check c/walkfast.cpp.

usage: walk_lean.py machine          about 3,700 small states, each run on the plain machine to the state `next` gives (1 s)
       walk_lean.py A|E|D ROUNDS EVERY    the walk of the three holdouts, printed like walkfast's EVERY output

A state is (X, y, a, b, tail): segment 1^(X+1) 0 (10)^y, companion 1^(a+1) 0 (10)^b, tail ('P', c) or ('Q', h, k)."""
import sys
from collections import Counter

TM = '1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC'
T = {('ABCDEF'[i], b): None if r[3 * b] == '-' else (int(r[3 * b]), r[3 * b + 1] == 'R', r[3 * b + 2])
     for i, r in enumerate(TM.split('_')) for b in (0, 1)}
START = {'A': (397, 8, 0, 3, ('Q', 0, 48)), 'E': (6, 3, 12, 2, ('P', 69)), 'D': (434, 8, 0, 3, ('Q', 0, 53))}


def comp(X, y, a, b):
    if a >= 4:
        return X, y, a - 4, b + 2
    if X < 4 or a % 2:
        return None
    return (X - 4, y + 2, 2 * b - 2, 3) if a == 2 else (X - 4, y + 2, 2 * b - 4, 2)


def next_state(s):
    X, y, a, b, t = s
    c = comp(X, y, a, b)
    kind = 2 if a == 0 else 1 if a == 2 else 0
    if c is None:
        return None
    if t[0] == 'P':
        n = t[1]
        return None if n < 3 else c + (('Q', int(n % 2 == (kind == 0)), (n - (2, 3, 1)[kind]) // 2),)
    _, h, k = t
    if (h == 1) == (kind != 2):
        return None if k < 2 else c + (('P', 5 * k + (11 if kind == 0 else 9)),)
    if k < (5, 5, 4)[kind]:
        return None
    return (4 * k - (8, 10, 6)[kind], 8, 0, 3, ('Q', int(k % 2 == (kind == 2)), (k - (5, 5, 4)[kind]) // 2))


def cells(blocks):
    return [int(c) for x, p in blocks for c in '0' + '1' * (x + 1) + '0' + '10' * p]


def tail(t):
    return [(0, t[1])] if t[0] == 'P' else [(2 * t[1], 2 * t[2] + 4), (0, 0), (0, t[2] - 1)] if t[2] else [(2 * t[1], 4)]


def tape(s, frozen):
    c = cells(frozen + [s[:2], s[2:4]] + tail(s[4]))
    return c if s[4][0] == 'P' or s[4][2] else c + [0, 1, 0, 0]


def reaches(l, goal, limit=60000):
    l, r, q = [0, 0] + l, [], 'A'
    goal = [0, 0] + goal
    for i in range(limit):
        if i and q == 'A' and not r and len(l) == len(goal) and l == goal:
            return True
        x = T[q, r.pop() if r else 0]
        if x is None:
            return False
        if x[1]:
            l.append(x[0])
        else:
            r.append(x[0])
            r.append(l.pop())
        q = x[2]
    return False


def machine():
    cnt, F = Counter(), [(3, 2)]
    for X in (4, 7, 9):
        for y in (2, 3, 8):
            for a, b in [(0, 3), (0, 5), (2, 2), (2, 3), (2, 4), (4, 2), (4, 3), (6, 0), (8, 0), (6, 2), (10, 5)]:
                for t in [('P', c) for c in range(3, 15)] + [('Q', h, k) for h in (0, 1) for k in range(2, 16)]:
                    s = X, y, a, b, t
                    g = next_state(s)
                    if g is None:
                        cnt['undefined'] += 1
                        continue
                    push = t[0] == 'Q' and g[4][0] == 'Q'
                    c = comp(X, y, a, b)
                    cnt[reaches(tape(s, F), tape(g, F + [c[:2], c[2:]] if push else F))] += 1
    print(dict(cnt), 'BAD' if cnt[False] else 'ALL OK')
    return cnt[False] > 0


def main(argv):
    if argv[0] == 'machine':
        return machine()
    s, n, every, r = START[argv[0]], int(argv[1]), int(argv[2]), 0
    if s[4][0] == 'P':
        s = next_state(s)
    while r < n:
        s = next_state(s)
        if s[4][0] == 'P':
            s = next_state(s)
        r += 1
        if r % every == 0:
            print(r, s[4][1], s[2], s[3], s[4][2] % 1000000007, s[4][2].bit_length())


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
