#!/usr/bin/env python3
"""The round rule proved in lean/Rounds.lean (`Next`) and lean/AllRounds.lean (`HardNext`, `Fatal`), run on numbers.

A round start X(m, j, [n1, .., nk, N]) is the tape (state B)
    chain(m) (00010)^v(m) 00011101 B> 0000101 (10100)^j 1000 (10100)^n1 1000 .. 1000 (10100)^N 1
with v = 0, 1, 3, 6, 11, 19, .. and chain(0) = 1101, chain(1) = 11011101, chain(m+2) = chain(m) (00010)^v(m) 00011101.

usage: roundmap.py check [N]     the rule against direct simulation, on N random starts (default 60; every kind of round)
       roundmap.py hard [N]      the same for the hard rounds and the halt (default 60)
       roundmap.py far [ROUNDS]  follow the three runs for ROUNDS rounds (default 20,000,000; 1 min) and list the
                                 hard rounds (a used-up counter in front of a first block larger than v(m+1) - 2);
                                 stops at a hard round other than `mid`
"""
import math
import random
import sys
from collections import deque

T = {'A': ((1, 1, 'B'), (0, 1, 'A')), 'B': ((0, 1, 'C'), (0, -1, 'B')), 'C': ((1, -1, 'D'), (1, 1, 'F')),
     'D': ((1, -1, 'E'), (1, 1, 'A')), 'E': ((1, 1, 'D'), (1, 1, 'B')), 'F': ((1, -1, 'A'), None)}
V = [0, 1]
while len(V) < 2000:
    V.append(V[-1] + V[-2] + 2)
# machine, state of this table it starts in, step of the round start, numbers (start0, start1, start2 of SameTable.lean)
RUNS = [('1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---', 'A', 40585669, (1, 11, [4, 12, 26, 49, 287, 387, 779])),
        ('1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---', 'C', 9636175, (1, 9, [4, 12, 26, 49, 96, 565])),
        ('1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---', 'D', 735198450,
         (1, 7, [4, 6, 12, 28, 53, 309, 417, 832, 4977]))]


def nxt(m, j, ns):
    """`Next` of Rounds.lean; None at a hard round."""
    r, n, v = ns[:-1], ns[-1], V[m]
    s = sum(r)
    if j >= v + 2:
        e = j - v - 2
        return m + 1, e + 1, r + [n + 1, n + 1 + e + s]
    if j == v + 1:
        a, w = r[0], V[m + 1]
        return None if a + 2 > w else (m - 1, w + 1, [a + 1] + r[1:] + [n + 1, 3 * n + 3 * (s - a) + a + w])
    if j == v:
        return m - 1, V[m + 1] + 1 + r[0], r[1:] + [n + V[m + 1] + 2]
    if j == v - 1:
        e = 2 * v + 1 - V[m - 2] - 2
        return m - 1, e + 1, r + [2 * n + 1 + s, 2 * n + 1 + s + e + s]
    return m - 2, v + j + 2, r + [2 * n + s + (v - j - 2) + 1]


def hard(m, a, r, n):
    """(kind, next start) of the hard round X(m, v(m) + 1, [a] + r + [n]): `HardNext`; ('halt', None): `Fatal`;
    (None, None) for the sizes not covered: `Exact` (lean/RoundMap.lean)"""
    v, w, b, s = V[m], V[m + 1], V[m + 3], sum(r)
    n2, r2 = n + a + s, r + [n + 1]
    if a == w - 1:
        x = 2 * n2 + 1 + sum(r2)
        return 'low', (m, v + 2, [a + 1] + r2 + [x, x + v + 1 + a + 1 + sum(r2)])
    if w + 2 <= a <= b - 3:
        return 'mid', (m, v + 2, [a + 1] + r2 + [n2 + 1, 6 * n + 6 * s + 4 * a + v + 4])
    n3, r3 = n2 + a - w - 1 + sum(r2), r2 + [n2 + 1]
    if a == b - 2:
        x = 2 * n3 + 1 + sum(r3)
        return 'top', (m + 1, 1, [a + 1] + r3 + [x, x + a + 1 + sum(r3)])
    if b + 1 <= a <= 2 * b - 2:
        n4, r4 = n3 + a - b + sum(r3), r3 + [n3 + 1]
        return 'upper', (m + 1, 1, [a + 1] + r4 + [2 * n4 + 1 + sum(r4) + 2 * b - a - 2])
    if a == w:                                    # the first block merges with the next one
        x, *rest = r + [n + 1]
        return 'merge', (m, v + 2, [w + 1 + x] + rest + [n + w + s + w + v + 4])
    if a == b - 1:
        x, *rest = r3
        return 'mergetop', (m + 1, 1, [a + 1 + x] + rest + [n3 + a + 3])
    return ('halt', None) if a >= 2 * b and m else (None, None)


def chain(m):
    if m < 2:
        return ('1101', '11011101')[m]
    return chain(m - 2) + '00010' * V[m - 2] + '00011101'


def tape(m, j, ns):
    return (chain(m) + '00010' * V[m] + '00011101',
            '0000101' + '10100' * j + ''.join('1000' + '10100' * n for n in ns) + '1')


def reaches(s, t, limit):
    """steps from X(s) to X(t), or to the halt if t is None; None if not reached"""
    L, R = tape(*t) if t else ('', '')
    l, r = [int(c) for c in tape(*s)[0]], [int(c) for c in reversed(tape(*s)[1])]
    R, q, n = [int(c) for c in reversed(R)], 'B', 0
    L = [int(c) for c in L]
    while n < limit:
        if n and t and q == 'B' and len(l) == len(L) and l == L:
            i = 0
            while i < len(r) and not r[i]:
                i += 1
            if r[i:] == R:
                return n
        a = r.pop() if r else 0
        if T[q][a] is None:
            return None if t else n
        w, d, q = T[q][a]
        if d == 1:
            l.append(w)
        else:
            r.append(w)
            r.append(l.pop() if l else 0)
        n += 1
    return None


def check(count):
    rng, kinds = random.Random(1), {}
    while sum(kinds.values()) < count:
        m = rng.randrange(5)
        j = max(1, V[m] + rng.choice([-9, -4, -3, -2, -1, 0, 1, 1, 2, 3, 6]))
        s = (m, j, [rng.randint(1, 9) for _ in range(rng.randint(1, 3))] + [rng.randint(3, 9)])
        t = nxt(*s)
        if t is None:
            continue
        n = reaches(s, t, 3 * 10**6)
        assert n, (s, t)
        k = 'up' if j > V[m] + 1 else {1: 'bump', 0: 'eat', -1: 'below'}.get(j - V[m], 'down')
        kinds[k] = kinds.get(k, 0) + 1
    print('random starts, each next round start reached exactly:', kinds)


def check_hard(count):
    rng, kinds = random.Random(1), {}
    while sum(kinds.values()) < count:
        m = rng.choice([1, 1, 2])
        w, b = V[m + 1], V[m + 3]
        a = rng.choice([w - 1, w, rng.randint(w + 2, b - 3), b - 2, b - 1, rng.randint(b + 1, 2 * b - 2),
                        2 * b + rng.randint(0, 9)])
        r, n = [rng.randint(1, 5) for _ in range(rng.randint(0, 2))], rng.randint(3, 5)
        k, t = hard(m, a, r, n)
        assert reaches((m, V[m] + 1, [a] + r + [n]), t, 2 * 10**8), (m, a, r, n, t)
        kinds[k] = kinds.get(k, 0) + 1
    print('random hard rounds, each next round start or halt reached exactly:', kinds)


def far(rounds):
    for name, _, _, (m, j, ns) in RUNS:
        # exact blocks while they can still be read, then only the size of the last block (float mantissa, exponent)
        q, n, s, ex = deque(ns[:-1]), ns[-1], sum(ns[:-1]), 0
        read, kept, seen, stop = 0, len(ns) - 1, [], None
        exact = True
        for k in range(rounds):
            v = V[m]
            new = None
            if j >= v + 2:
                e = j - v - 2
                new, n = n + 1, n + 1 + e + s
                s += new
                m, j = m + 1, e + 1
            elif j == v + 1:
                a, w = q[0], V[m + 1]
                if a + 2 > w:
                    if not (kept == 400 and w + 2 <= a <= V[m + 3] - 3):
                        stop = k                          # not a `mid` round, or the blocks are still being listed
                        break
                    seen.append(k)
                    q[0] = a + 1                          # two new blocks, beyond the 400 that are listed
                    x, y = n + 1, n + s + 1
                    n, s, j = 6 * n + 6 * (s - a) + 4 * a + v + 4, s + 1 + x + y, v + 2
                    if n > 1e200:
                        n, s, ex = n / 1e200, s / 1e200, ex + 200
                    continue
                q[0] = a + 1
                new, n = n + 1, 3 * n + 3 * (s - a) + a + w
                s += new + 1
                m, j = m - 1, w + 1
            elif j == v:
                a, w = q.popleft(), V[m + 1]
                read += 1
                s -= a
                n += w + 2
                m, j = m - 1, w + 1 + a
            elif j == v - 1:
                e = 2 * v + 1 - V[m - 2] - 2
                new, n = 2 * n + 1 + s, 2 * n + 1 + s + e + s
                s += new
                m, j = m - 1, e + 1
            else:
                n = 2 * n + s + (v - j - 2) + 1
                m, j = m - 2, v + j + 2
            if new is not None and kept < 400:
                assert exact
                q.append(new)
                kept += 1
                if kept == 400:
                    exact, n, s = False, float(n), float(s)
            if not exact and n > 1e200:
                n, s, ex = n / 1e200, s / 1e200, ex + 200
        print(name, 'stops at round %d' % stop if stop is not None else '%d rounds' % rounds,
              '; hard rounds after', seen or 'none',
              '; level %d, blocks read %d, last block about 10^%d' % (m, read, ex + math.log10(n)), flush=True)


if __name__ == '__main__':
    if sys.argv[1:2] == ['check']:
        check(int(sys.argv[2]) if len(sys.argv) > 2 else 60)
    elif sys.argv[1:2] == ['hard']:
        check_hard(int(sys.argv[2]) if len(sys.argv) > 2 else 60)
    elif sys.argv[1:2] == ['far']:
        far(int(sys.argv[2]) if len(sys.argv) > 2 else 20000000)
    else:
        sys.exit(__doc__)
