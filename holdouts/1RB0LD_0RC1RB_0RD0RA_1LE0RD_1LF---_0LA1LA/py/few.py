#!/usr/bin/env python3
"""Which starts (x, 11) of the round map halt?  Checks lean/Few.lean and counts the halting x.  A turn is one round.

  bound   starts x < 2^e that halt within R + 1 turns against 4^(R + 1); no two of them have the same history
  pairs   random x against x + 6^j with the same history: the order `Ord` of lean/Few.lean at every turn
  late    of the x < 2^12, how many halt within 10, 100, 1,000 and 10,000 turns
"""
import random
import sys

START = 11


def turn(x, c):
    """`rnext` of lean/RoundsTM.lean, or None for a halt."""
    if 2 * x <= c:
        return 3 * x + 3, c + 2 - 2 * x
    if 2 * x <= c + 2:
        return None
    return x - c // 2 - 2, 3 * (c // 2) + (8 if c % 2 else 5)


def kind(x, c):
    """`kind` of lean/Few.lean."""
    return 0 if 2 * x <= c + 1 else 1 + c % 2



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
                assert s[0] < t[0] and s[1] >= t[1]
                ran += 1
        print(f"2,000 pairs in order for {ran} turns with the same history")
    elif what == "late":
        ends = [len(h) for x in range(2 ** 12) if (h := history(x, 10 ** 4)) is not None]
        print("halts:", [sum(e <= t for e in ends) for t in (10, 100, 1000, 10000)])
    else:
        for e in (6, 10, 14, 17):
            for R in (0, 3, 9, 39):
                h = [k for x in range(2 ** e) if (k := history(x, R + 1)) is not None]
                assert len(h) == len(set(h)) < 4 ** (R + 1)
                print(f"e = {e}, R = {R}: {len(h)} halting, bound 4^{R + 1}")


if __name__ == "__main__":
    main()
