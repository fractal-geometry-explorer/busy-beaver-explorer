#!/usr/bin/env python3
"""Few starts of the halving map lead to a halt: the counts behind lean/Few.lean.

A state (l, a, m, ys) is the frame hv l a m R of halving.py with R = [1, 0, y1, 0, y2, ...]: the block of m ones is halved
next, a is the block on its left, l are the blocks further left, ys the blocks already done.  A turn is one halving.
It ends at the wall: a + m // 2 = 0 (the machine halts) or 1 (a block of length 0 appears; not followed further).

  bound   compares the turn with halving.nxt, and counts, for several fixed l and a, the x < 2^12 that end from (l, a, x)
          within R + 1 turns, against 4^(R + 1)
  pairs   pairs of starts x < z with the same history: the order `Ord` of lean/Few.lean holds at every turn, not both end
  late    how many x < 2^12 end from ([244, 247, 5], 187, x), a start of the real run for x = 81, within 10, 100, 1,000 and
          10,000 turns, how many of them halt, and the first end of the real run
"""
import random
import sys

from halving import nxt

STARTS = [([244, 247, 5], 187), ([], 0), ([], 7), ([2], 2), ([3, 40, 2, 6], 9)]


def turn(s):
    l, a, m, ys = s
    k = m // 2
    if m % 2:
        return None if a + k <= 1 else (l[1:], l[0] if l else 0, a + k - 1, [k + 1] + ys)
    if not ys:
        return (l, a + k + 4, k - 1, []) if k else (l[1:], l[0] if l else 0, a + 2, [])
    left = [y + 1 for y in ys[-2::-1]] + [k + 1, a + k + 4] + l
    return left[1:], left[0], ys[-1] - 1, []


def kind(s):
    return (1 if s[1] + s[2] // 2 == 1 else 0) if s[2] % 2 else 2 if s[2] else 1


def frame(s):
    right = [1]
    for y in s[3]:
        right += [0, y]
    return "hv", s[0], s[1], s[2], right


def end_turn(s, most):
    """(number of the turn that ends, whether it is a halt), or None."""
    for k in range(1, most + 1):
        t = turn(s)
        if t is None:
            return k, s[1] + s[2] // 2 == 0
        s = t
    return None


def le(u, v):
    return len(u) == len(v) and all(x <= y for x, y in zip(u, v))


def before(s, t):
    good = min(s[0], default=2) >= 2 and (s[1] >= 2 or not s[0]) and min(s[3], default=1) >= 1 and (s[2] or not s[3])
    return (good and le(s[0], t[0]) and s[1] <= t[1] and s[2] <= t[2] and le(s[3], t[3]) and s[:3] != t[:3])


def bound():
    n = 0
    for l, a in STARTS:
        for x in range(300):
            s = (l, a, x, [])
            for _ in range(60):
                f, t = frame(s), turn(s)
                if t is None:
                    if s[1] + s[2] // 2 == 0:
                        assert nxt(f) is None
                    break
                for _ in range(s[2] // 2 + len(s[3]) + 2):
                    f = nxt(f)
                    if f == frame(t):
                        break
                assert f == frame(t), (s, t, f)
                n, s = n + 1, t
    print(f"{n} turns agree with the halving map")
    for l, a in STARTS:
        t = [end_turn((l, a, x, []), 8) for x in range(2**12)]
        row = [sum(1 for k in t if k and k[0] <= R + 1) for R in range(8)]
        assert all(c < 4**(R + 1) for R, c in enumerate(row))
        print(f"l = {l}, a = {a}: ends within 1..8 turns", row)


def pairs():
    random.seed(1)
    n = 0
    for _ in range(4000):
        l, a = random.choice(STARTS)
        x = random.randrange(2**12)
        s, t = (l, a, x, []), (l, a, x + 2**random.randrange(12), [])
        for _ in range(3000):
            assert before(s, t), (s, t)
            n += 1
            u, v = turn(s), turn(t)
            same = kind(s) == kind(t)
            assert not (same and u is None and v is None), (s, t)
            if not same or u is None or v is None:
                break
            s, t = u, v
    print(f"{n} pairs of states with the same history: all in order, no two end together")


def late():
    t = [end_turn(([244, 247, 5], 187, x, []), 10000) for x in range(2**12)]
    for name, only in (("ends", False), ("halts", True)):
        print(f"{name} of 4,096 starts within 10, 100, 1,000, 10,000 turns:",
              [sum(1 for k in t if k and k[0] <= m and (k[1] or not only)) for m in (10, 100, 1000, 10000)])
    print("the real run, x = 81:", end_turn(([244, 247, 5], 187, 81, []), 10**6))


if __name__ == "__main__":
    {"bound": bound, "pairs": pairs, "late": late}[sys.argv[1] if len(sys.argv) > 1 else "bound"]()
