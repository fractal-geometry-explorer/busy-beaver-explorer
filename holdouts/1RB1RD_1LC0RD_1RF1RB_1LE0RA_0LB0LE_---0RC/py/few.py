#!/usr/bin/env python3
"""Which starts C(0, a, 0), one block of a ones, halt under DeepMind's map?  Checks lean/Few.lean and counts the halting a.

  bound   starts a < 2^m that halt within R + 1 turns against 7^(R + 1); no two of them have the same history
  pairs   random a against a + 6^j with the same history: the order `Ord` of lean/Few.lean at every turn
  sizes   for a in [2^j, 2^(j+1)): how many halt within 1,000 turns, and how many come to C(0, 11, b), from which the machine never halts
  growth  bits gained in 1,000 turns from random starts of 2,000 bits

States are (0, k, a, b) for C k a b and (1, k, b, w) for a drain D k b w.
"""
import random
import sys


def turn(s):
    """`turn` of lean/Few.lean, or None for a halt."""
    d, k, a, b = s
    if d:
        b, w = a, b
        if b == 5:
            return None
        if b < 4:
            return 0, k, (5 * (b // 2 - 1) + w + 6 if b == 2 else w + 1), int(b == 3)
        if b % 2 == 0:
            return 0, k, 5 * (b // 2 - 1) + w + 6, 0
        q, r = divmod(b // 2 - 3, 3)
        return (0, k, 6 * q + w + 7, 0) if r == 0 else (0, k, 5 * q + w + 6, q + 2) if r == 1 else (1, k, q, 5 * q + w + 12)
    if a == 0:
        return None
    if a % 2 == 0:
        if b == 0:
            return 0, 0, 5 * (k + a // 2 - 1) + 6, 0
        if a > 2:
            return 1, k + 1, b, a - 3
        return (0, k + 1, b + 1, 0) if b % 2 else (0, 0, 5 * k + 6, 1) if b == 2 else (0, k + 1, b - 3, 1)
    q, r = divmod(a, 6)
    k, b = k + q, b + q
    if r == 1:
        return None if b < 2 else (1, 0, b - 2, 5 * k + 7)
    return (0, 0, 5 * k + b + 6, 0) if r == 3 else (0, 0, 5 * k + 6, b + 1)


def kind(s):
    """`kind` of lean/Few.lean."""
    d, _, a, b = s
    if d:
        return 0 if a % 2 == 0 else 4 if a == 5 else 1 + a // 2 % 3
    if a == 0:
        return 5
    if a % 2 == 0:
        return 0 if b == 0 else 1 if a == 2 else 2
    return 1 if a == 1 and b < 2 else 3 + a % 6 // 2


def history(a, turns):
    """The history up to the halt, or None."""
    s, h = (0, 0, a, 0), []
    while len(h) < turns:
        h.append(kind(s))
        s = turn(s)
        if s is None:
            return tuple(h)
    return None


def end(a):
    """How the start C(0, a, 0) ends within 1,000 turns."""
    s = 0, 0, a, 0
    for _ in range(1000):
        if s[:3] == (0, 0, 11):
            return "never"
        s = turn(s)
        if s is None:
            return "halt"
    return "open"


def low(b, b2):
    return b < b2 or b == b2 <= 1


def ordered(s, t):
    """`Ord` of lean/Few.lean."""
    return s[:2] == t[:2] and (low(s[2], t[2]) and s[3] < t[3] if s[0] else s[2] < t[2] and low(s[3], t[3]))


def main():
    what = sys.argv[1] if len(sys.argv) > 1 else "bound"
    random.seed(1)
    if what == "pairs":
        ran = 0
        for _ in range(2000):
            a = random.getrandbits(random.choice((6, 12, 40, 300)))
            s, t = (0, 0, a, 0), (0, 0, a + 6 ** random.randrange(1, 200), 0)
            while s and t and kind(s) == kind(t):
                s, t = turn(s), turn(t)
                assert s or t
                if not (s and t):
                    break
                assert ordered(s, t)
                ran += 1
        print(f"2,000 pairs in order for {ran} turns with the same history")
    elif what == "sizes":
        ends = [[end(a) for a in range(2 ** j, 2 ** (j + 1))] for j in range(2, 14)]
        print("halts:", [e.count("halt") for e in ends])
        print("never:", [e.count("never") for e in ends])
    elif what == "growth":
        bits = 0
        for _ in range(200):
            s = 0, 0, random.getrandbits(2000) | 1 << 2000, 0
            for _ in range(1000):
                s = turn(s)
            bits += sum(s[1:]).bit_length() - 2001
        print(f"2,001 bits, 1,000 turns: {bits / 200:.1f} bits gained on average")
    else:
        for m in (6, 10, 14, 17):
            for R in (0, 3, 9, 39):
                h = [x for a in range(2 ** m) if (x := history(a, R + 1)) is not None]
                assert len(h) == len(set(h)) < 7 ** (R + 1)
                print(f"m = {m}, R = {R}: {len(h)} halting, bound 7^{R + 1}")


if __name__ == "__main__":
    main()
