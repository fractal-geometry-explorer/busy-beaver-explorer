"""The run of DeepMind's map (lean/DMMap.lean) one level at a time, on small numbers, exactly.

Every round starts at A(2, b).  Level i: b = 2^(i+2) - 4 - i + v with 0 <= v, and b too small for level i+1.  At the start of an odd level I
the number v = s is of the size of I, although b has about I binary digits.  So all numbers of the level are kept as

    N = y * 2^I + r        (y, r fractions, r with an odd denominator)

and compared by y first.  This is exact as long as the parts r are far smaller than 2^I; `cmp` checks that at every comparison.
A chain of steps A -> A whose parts y come back is a cycle on which the parts r obey an affine rule, so it is done at once (`level`, "jump").

usage: python3 levels.py check [LEVEL=3000]         against the map itself, with full numbers, at every odd level (10 s)
       python3 levels.py run FROM TO                the run from the normal start of the odd level FROM
"""
import sys
from collections import Counter
from fractions import Fraction as F

ZERO = F(0)
jumps = Counter()


class Halt(Exception):
    """A(a, a) is reached: (level at the start, its start, level, round, step)"""


def binlog(q):
    """about log2(q), off by less than 1"""
    return q.numerator.bit_length() - q.denominator.bit_length()


def cmp(a, b, I):
    dy = a[0] - b[0]
    if dy:
        dr = b[1] - a[1]
        if dr and I + binlog(abs(dy)) < binlog(abs(dr)) + 4: raise ValueError('close comparison')
        return 1 if dy > 0 else -1
    dr = a[1] - b[1]
    return (dr > 0) - (dr < 0)


def size(a, I): return I + binlog(a[0]) if a[0] else binlog(a[1])


def double(a, n, I):
    """a * 2^n"""
    if n > I // 2:
        if a[0]: raise ValueError('number too large')
        return a[1] * F(2)**(n - I), ZERO
    return a[0] * 2**n, a[1] * 2**n


def leap(a, b, I):
    """all doublings a -> 2a + 2, b -> b - a - 1 until a >= b (`leapA` in lean/Levels.lean); also their number"""
    total = 0
    while cmp(a, b, I) < 0:
        a2 = a[0], a[1] + 2
        n = max(size((b[0], b[1] + 2), I) - size(a2, I), 0) + 2
        while n > 0:
            P = double(a2, n, I)
            room = b[0] + a[0], b[1] + n + a2[1]
            if cmp(P, room, I) <= 0: break
            n -= 1
        if n == 0: raise ValueError('no doubling')
        a, b = (P[0], P[1] - 2), (room[0] - P[0], room[1] - P[1])
        total += n
    return a, b, total


def odd(r): return r.numerator & 1


def normal(i):
    """the start of level i + 1 after an even level i that ends in x = 0 (`even_exit` in lean/Levels.lean)"""
    q = 0
    while i + q + 8 > 8 << q: q += 1
    return (8 << q) - i - 3


def push(a, b, I, steps):
    """how the small part of a grows with that of b over some steps A -> A"""
    al, be = ZERO, F(1)
    for _ in range(steps):
        a, b, n = leap(a, b, I)
        for _ in range(n): al, be = 2 * al, be - al
        al, be = al - be, 2 * be
        a, b = (a[0] - b[0], a[1] - b[1] + 1), (2 * b[0], 2 * b[1] + 2)
    return al


def level(I, s):
    """from the start s of the odd level I to the next odd level: (that level, its start, rounds, smallest a - b on small numbers)"""
    if 0 < 3 * s <= I: return I + 2, normal(I + 1), 0, None                       # `two_levels`
    b = F(4), F(s - 4 - I)
    if I + 1 < 3 * s:                                                            # `odd_run`
        W = 3 * s + 8 + I
        t = max((I + 3 - W.bit_length()) // 2 - 20, 0)
        b = 4 + F(W) * F(2)**(2 * t - I) / 3, F(-8 - I, 3) - 4 - I
    i, rounds, near = I, 0, None
    while True:
        while cmp((F(2)**(i + 3 - I), ZERO), (b[0], b[1] + 5 + i), I) <= 0: i += 1
        D = F(2)**(i + 2 - I)
        x, v = (2 * D - b[0], -8 - 2 * i - b[1]), (b[0] - D, b[1] + 4 + i)
        if i > I and i % 2 and v[0] == 0:
            assert v[1].denominator == 1 and v[1] > 0
            return i, int(v[1]), rounds, near
        if i % 2 == 0:                                                           # `even_level`
            P = 1 << (2 * i + 7).bit_length()
            if x[1].numerator % P == 0 and cmp(x, (ZERO, ZERO), I) >= 0: return i + 1, normal(i), rounds, near
        rounds += 1
        if rounds > 3000: raise ValueError('too many rounds')
        a, r, seen = (ZERO, F(2)), 0, {}
        while True:
            a, b, n = leap(a, b, I)
            if a == b: raise Halt(I, s, i, rounds, r)
            d = a[0] - b[0], a[1] - b[1] - 1
            if d[0] == 0: near = min(near, d[1] + 1) if near else d[1] + 1
            if odd(d[1]): break
            a, b = (d[0], d[1] + 2), (2 * b[0], 2 * b[1] + 2)
            r += 1
            if r > 20000: raise ValueError('long chain')
            if r == 1: count = 0
            else: count += n + 1
            key = a[0], b[0]
            if a[0] and key in seen:                                             # the large parts are in a cycle
                a0, b0, r0, count0 = seen[key]
                q = 2**(count - count0)
                total, grow = a[1] + b[1], a[1] + b[1] - a0[1] - b0[1]
                h = push(a0, b0, I, r - r0) * grow
                g = a[1] - q * a0[1] + h                                         # after t more cycles: a' = q a + g + h t
                C = -h / (q - 1)
                B = (C - g) / (q - 1)
                A = a[1] - B                                                     # so a = A q^t + B + C t
                if A == 0: raise ValueError('fixed point')
                t = (I - 60 - binlog(abs(A))) // (count - count0)
                if t > 3:
                    top = A * F(2)**((count - count0) * t - I)
                    a = a[0] + top, B + C * t
                    b = b[0] - top, total + grow * t - a[1]
                    jumps[count - count0] += 1
                    seen, count = {}, 0
                    r += 1
                    continue
            seen[key] = a, b, r, count
        c = b[0], b[1] + 1
        a, b, n = leap((ZERO, F(2)), d, I)
        b = (4 * a[0] + 2 * c[0], 4 * a[1] + 2 * c[1] + 6) if a == b else (2 * a[0] + 2 * c[0], 2 * a[1] + 2 * c[1] + 2)


def starts(top):
    """the starts of the odd levels in the run from blank tape, by the map on full numbers (jumps over doublings only)"""
    def up(a, b):
        while a < b:
            n = max((b + a + 2).bit_length() - (a + 2).bit_length() - 1, 0)
            P = a + 2 << n
            if P > b + n + a + 2: a, b = 2 * a + 2, b - a - 1
            else: a, b = P - 2, b + n + a + 2 - P
            if n == 0: a, b = 2 * a + 2, b - a - 1
        return a, b
    b, last = 0, 0
    while True:
        i = max((b + 4).bit_length() - 3, 0)
        while 8 << i <= b + 5 + i: i += 1
        while 4 << i > b + 4 + i: i -= 1
        if i > top: return
        if i % 2 and i > last:
            last = i
            yield i, b + 4 + i - (4 << i)
        a = 2
        while True:
            a, b = up(a, b)
            assert a != b, 'halt'
            d = a - b - 1
            if d % 2: break
            a, b = d + 2, 2 * b + 2
        c = b + 1
        a, b = up(2, d)
        b = 4 * a + 2 * c + 6 if a == b else 2 * a + 2 * c + 2


def check(top):
    """every odd level from 101 on, from the start that the full run has there, to the next one"""
    S = [z for z in starts(top) if z[0] > 100]
    for (I, s), nxt in zip(S, S[1:]): assert level(I, s)[:2] == nxt, (I, s)
    print(f'{len(S) - 1} odd levels up to {S[-1][0]}: the next start is that of the full run; {sum(s != normal(I - 1) for I, s in S)} unusual starts; '
          f'cycles jumped, by length: {sorted(jumps.items())}')


def run(I, top):
    s, most, unusual, near = normal(I - 1), 0, 0, []
    while I < top:
        J, t, rounds, z = level(I, s)
        most = max(most, rounds); unusual += s != normal(I - 1)
        if z is not None and z.denominator == 1: near.append((int(z), I))
        I, s = J, t
    print(f'level {I}, start {s} (normal: {normal(I - 1)}); most rounds in a level {most}, unusual starts {unusual}; closest a - b: {sorted(near)[:6]}')


if __name__ == '__main__':
    if sys.argv[1] == 'check': check(int(sys.argv[2]) if len(sys.argv) > 2 else 3000)
    else: run(int(sys.argv[2]) | 1, int(sys.argv[3]))
