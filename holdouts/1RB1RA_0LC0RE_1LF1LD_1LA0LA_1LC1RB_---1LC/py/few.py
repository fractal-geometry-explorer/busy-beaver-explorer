#!/usr/bin/env python3
"""Which starts (0, u, u + 3) of the doubling map halt?  Checks lean/Few.lean and counts the halting u.

  bound   starts u < 2^m that halt within R + 1 operations against 5^(R + 1); no two of them have the same history
  pairs   random u against u + 2^j with the same history: the order `Ord` of lean/Few.lean at every operation
  sizes   for u in [2^j, 2^(j+1)), each start followed until v is 2^12 times larger: how many halt
"""
import random
import sys


def op(c, u, v):
    """`op` of lean/Doubling.lean, or None for a halt."""
    if 2 * u < v:
        return c, 2 * u, v + 1
    if c:
        return (c - 1, 1, v + 2) if 2 * u == v else (c - 1, 2 * u - v, v + 1)
    return None if 2 * u == v else (2 * (v - u - 1), 2 * u - v, 2 * u - v + 3)


def kind(c, u, v):
    """`kind` of lean/Few.lean."""
    return 0 if 2 * u < v else 1 if c == 0 else 2 if 2 * u == v else 3


def history(u, ops):
    """The history up to the halt within `ops` operations, or None."""
    s, h = (0, u, u + 3), []
    while len(h) < ops:
        h.append(kind(*s))
        s = op(*s)
        if s is None:
            return tuple(h)
    return None


def halts(u, top):
    s = 0, u, u + 3
    while s and s[2] < top:
        s = op(*s)
    return s is None


def ordered(s, t):
    """`Ord` of lean/Few.lean."""
    return t[0] <= s[0] and s[1] < t[1] and t[2] - t[1] <= s[2] - s[1]


def main():
    what = sys.argv[1] if len(sys.argv) > 1 else "bound"
    random.seed(1)
    if what == "pairs":
        ran = 0
        for _ in range(2000):
            u = random.getrandbits(random.choice((6, 12, 40, 300))) + 1
            w = u + 2 ** random.randrange(1, 400)
            s, t = (0, u, u + 3), (0, w, w + 3)
            while s and t and kind(*s) == kind(*t):
                s, t = op(*s), op(*t)
                assert s or t
                if not (s and t):
                    break
                assert ordered(s, t)
                ran += 1
        print(f"2,000 pairs in order for {ran} operations with the same history")
    elif what == "sizes":
        print("halts:", [sum(halts(u, u << 12) for u in range(2 ** j, 2 ** (j + 1))) for j in range(1, 9)])
    else:
        for m in (6, 10, 14):
            for R in (0, 3, 9, 39, 399):
                h = [x for u in range(1, 2 ** m) if (x := history(u, R + 1)) is not None]
                assert len(h) == len(set(h)) < 5 ** (R + 1)
                print(f"m = {m}, R = {R}: {len(h)} halting, bound 5^{R + 1}")


if __name__ == "__main__":
    main()
