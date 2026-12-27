#!/usr/bin/env python3
"""Which starts B(x, 2) halt?  Checks lean/Few.lean and counts the halting x.

  bound   starts x < 2^e that halt within R + 1 turns against 7^(R + 1); no two of them have the same history
  pairs   random x against x + 6^j with the same history: the order `Ord` of lean/Few.lean at every turn
  late    of the x < 2^12, how many halt within 10, 100, 1,000 and 10,000 turns
"""
import random
import sys

START = 2


def turn(x, y):
    """`turn` of lean/Few.lean: the next visit B(x, y), or None for a halt."""
    d = 2 * x - y
    if d == -1:
        return None
    if d in (0, -2, -3, 1, 3):
        return 2, 4 * x + {0: 4, -2: 2, -3: 4, 1: -2, 3: 0}[d]
    if d < 0:
        return 2 * x + 2, -d - 3
    return (y + 3, d - 3) if y % 2 else (y + 2, d)


def kind(x, y):
    """`kind` of lean/Few.lean."""
    d = 2 * x - y
    return 3 if d in (-2, -3) else 4 if d in (0, 1) else 5 if d == 3 else 2 if d < 0 else y % 2


def wiki(x, y):
    """`op` of lean/Tent.lean, the wiki's rule map; it also stops at visits with y = 0."""
    h = y // 2
    if y % 2 == 0:
        return (2 * h + 2, 2 * x - 2 * h) if x >= h else (2 * x + 2, 2 * h - 2 * x - 3) if x + 1 < h else (2 * x + 1, 0)
    if x > h + 1:
        return 2 * h + 4, 2 * x - 2 * h - 4
    return (2, 4 * x - 2) if x == h + 1 else (2 * x + 2, 2 * h - 2 * x - 2) if x < h else None



def history(x, turns):
    """The history up to the halt, or None."""
    s, h = (x, START), []
    while len(h) < turns:
        h.append(kind(*s))
        s = turn(*s)
        if s is None:
            return tuple(h)
    return None


def main():
    what = sys.argv[1] if len(sys.argv) > 1 else "bound"
    random.seed(1)
    if what == "pairs":
        ran = 0
        for _ in range(2000):
            x = random.getrandbits(random.choice((6, 12, 40, 300)))
            s, t = (x, START), (x + 6 ** random.randrange(1, 200), START)
            while s and t and kind(*s) == kind(*t):
                s, t = turn(*s), turn(*t)
                assert s or t
                if not (s and t):
                    break
                assert s != t and (s[0] - t[0]) * (s[1] - t[1]) <= 0
                ran += 1
        print(f"2,000 pairs in order for {ran} turns with the same history")
    elif what == "late":
        ends = [len(h) for x in range(2 ** 12) if (h := history(x, 10 ** 4)) is not None]
        print("halts:", [sum(e <= t for e in ends) for t in (10, 100, 1000, 10000)])
    else:
        for x in range(200):
            for y in range(500):
                s = wiki(x, y)
                if s and s[1] == 0:
                    s = wiki(*s)
                assert s == turn(x, y)
        for e in (6, 10, 14, 17):
            for R in (0, 3, 9, 39):
                h = [k for x in range(2 ** e) if (k := history(x, R + 1)) is not None]
                assert len(h) == len(set(h)) < 7 ** (R + 1)
                print(f"e = {e}, R = {R}: {len(h)} halting, bound 7^{R + 1}")


if __name__ == "__main__":
    main()
