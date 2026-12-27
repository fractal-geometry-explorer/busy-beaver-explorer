#!/usr/bin/env python3
"""Which starts `solid n`, one block of n ones, halt under DeepMind's map?  Checks lean/Few.lean and counts the halting n.

  bound   starts n < 2^m of either parity that halt within R + 1 turns against 13^(R + 1); no two of the same parity have the same history
  pairs   random n against n + 2^j with the same history: the order `Ord` of lean/Few.lean at every turn
  sizes   for n in [2^j, 2^(j+1)), each start followed until the tape is 2^30 times larger: how many halt
  growth  bits gained in 1,000 turns from random starts of 2,000 bits

States are (q, a, b, c) for E q a b c and (None, d, k, b, c) for F_even d k b c.
"""
import random
import sys


def mk(m, b, c):
    return m % 2, m, b, c


def c0(d, b, c):
    """`enterF_c0`."""
    if b % 2 == 0:
        return None, d, b // 2, c, 0
    if b == 1:
        return None
    return mk(d + c + 2, 3, 0) if b == 3 else mk(d + 1, b - 4, c + 3)


def turn(s):
    """`turn` of lean/Few.lean, or None for a halt."""
    if s[0] is None:
        _, d, k, b, c = s
        if k >= 2:
            return None, d + k // 2, k % 2, b + 3 * (k // 2), c
        if k == 1:
            return mk(b + 2, c + 3, 0) if d == 0 else (1, b + 4, c, 0) if d == 1 else mk(d - 1, b + 4, c)
        if b:
            return c0(d + 1, b, c)
        return (None, d + 1, 0, c, 0) if c else mk(d + 1, 3, 0)
    q, a, b, c = s
    if not q:
        if a % 2:
            return mk(b + 2, c + 3, 0) if a == 3 else None
        return None, 0, a // 2, b, c
    if a == 0:
        return c0(2, b, c) if b else mk(c + 1, 3, 0) if c else None
    if a % 2 == 0:
        return None, 1, a // 2, b, c
    if a == 1:
        return None
    return mk(b + 3, c + 3, 0) if a == 3 else (1, 3, b + 3 * (a - 3), c)


def kind(s):
    """`kind` of lean/Few.lean."""
    if s[0] is None:
        _, d, k, b, _ = s
        if k >= 2:
            return k % 2
        if k == 1:
            return 2 + d if d < 2 else 4 + d % 2
        return 6 if b == 0 else 7 if b % 2 == 0 else 8 if b == 1 else 9 if b == 3 else 10 + d % 2
    q, a, b, _ = s
    return 0 if not q or a == 1 else 1 + b % 2 if a == 3 else 3


def history(n, turns, top=None):
    """The history up to the halt, or None."""
    s, h = mk(n, 0, 0), []
    while len(h) < turns and (top is None or sum(s[1:]) < top):
        h.append(kind(s))
        s = turn(s)
        if s is None:
            return tuple(h)
    return None


def ordered(s, t):
    """`Ord` of lean/Few.lean."""
    if (s[0] is None) != (t[0] is None):
        return False
    if s[0] is None:
        (_, d, k, b, c), (_, d2, k2, b2, c2) = s, t
        return c == c2 and (d <= d2 and k < k2 and b <= b2 or k == k2 <= 1 and d < d2 and b < b2)
    (q, a, b, c), (q2, a2, b2, c2) = s, t
    return q == q2 and c == c2 and (q == a % 2 == a2 % 2 and a < a2 and b <= b2 or q == 1 and a == a2 == 3 and b < b2)


def main():
    what = sys.argv[1] if len(sys.argv) > 1 else "bound"
    random.seed(1)
    if what == "pairs":
        ran = 0
        for _ in range(2000):
            n = random.getrandbits(random.choice((6, 12, 40, 300)))
            s, t = mk(n, 0, 0), mk(n + 2 ** random.randrange(1, 400), 0, 0)
            while ordered(s, t) and kind(s) == kind(t):
                s, t = turn(s), turn(t)
                assert s and t and ordered(s, t)
                ran += 1
        print(f"2,000 pairs in order for {ran} turns with the same history")
    elif what == "sizes":
        print("halts:", [sum(history(n, 10 ** 9, n << 30) is not None for n in range(2 ** j, 2 ** (j + 1))) for j in range(2, 15)])
    elif what == "growth":
        bits = 0
        for _ in range(200):
            s = mk(random.getrandbits(2000) | 1 << 2000, 0, 0)
            for _ in range(1000):
                s = turn(s)
            bits += sum(s[1:]).bit_length() - 2001
        print(f"2,001 bits, 1,000 turns: {bits / 200:.1f} bits gained on average")
    else:
        for m in (6, 10, 14, 17):
            for R in (0, 3, 9, 39):
                h = [(n % 2, x) for n in range(2 ** m) if (x := history(n, R + 1)) is not None]
                assert len(h) == len(set(h)) < 2 * 13 ** (R + 1)
                print(f"m = {m}, R = {R}: {len(h)} halting, bound 2 * 13^{R + 1}")


if __name__ == "__main__":
    main()
