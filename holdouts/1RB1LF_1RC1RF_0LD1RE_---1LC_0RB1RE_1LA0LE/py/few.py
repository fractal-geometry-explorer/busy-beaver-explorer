#!/usr/bin/env python3
"""Which starts T(none, 2p, b) of the doubling map come to an exact hit 2u = v?  Checks lean/Few.lean.

  bound   starts b < 2^m with a hit within R + 1 operations against 3^(R + 1); no two of them have the same history
  pairs   random u against u + 2^j with the same history: the order `Ord` of lean/Few.lean at every operation
"""
import random
import sys


def turn(u, v):
    """`turn` of lean/Few.lean, or None for a hit."""
    return (2 * u, v + 1) if 2 * u < v else (2 * u - v, v) if 2 * u > v else None


def history(u, d, ops):
    """The operations up to the hit, or None."""
    s, h = (u, u + d), []
    while len(h) < ops:
        h.append(2 * s[0] < s[1])
        s = turn(*s)
        if s is None:
            return tuple(h)
    return None


def main():
    if sys.argv[1:] == ["pairs"]:
        random.seed(1)
        ran = 0
        for _ in range(2000):
            u = random.getrandbits(random.choice((6, 12, 40, 300))) + 2
            w, d = u + 2 ** random.randrange(1, 400), random.randrange(1, 9)
            s, t = (u, u + d), (w, w + d)
            while s and t and (2 * s[0] < s[1]) == (2 * t[0] < t[1]):
                s, t = turn(*s), turn(*t)
                assert s or t
                if not (s and t):
                    break
                assert s[0] < t[0] and t[1] - t[0] <= s[1] - s[0]
                ran += 1
        print(f"2,000 pairs in order for {ran} operations with the same history")
        return
    for p in (1, 2):
        for m in (6, 10, 14):
            for R in (3, 9, 39, 399):
                h = [x for b in range(2 ** m) if (x := history(b + 2, p + 1, R + 1)) is not None]
                assert len(h) == len(set(h)) < 3 ** (R + 1)
                print(f"p = {p}, m = {m}, R = {R}: {len(h)} with a hit, bound 3^{R + 1}")


if __name__ == "__main__":
    main()
