#!/usr/bin/env python3
"""Which starts with one block of x ones, `v [x] []`, halt under the map GA?  Checks the kinds of lean/Few.lean and counts the halting x.

  bound   starts x < 2^m that halt within R + 1 turns against 8^(R + 1); no two of them have the same history
  pairs   random x against x + 2^900 for 1,000 turns with the same history: the order `Ord` of lean/Few.lean
  late    how many of the x < 2^12 halt within 10, 100, 1,000 and 10,000 turns, and how many of 20,000 random x of 1,000 bits within 1,000

Add `sibling` as the last argument for 1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB, whose map differs in the row of a block 1.
"""
import random
import sys

SIBLING = sys.argv[-1] == "sibling"


def hd(s):
    return s[0] if s else 0


def inc(j, s):
    return [hd(s) + j] + s[1:]


def turn(gs, bs):
    """GA of lean/Map.lean, or None for a halt."""
    if hd(gs) == 0:
        return None
    k, t = gs[0], gs[1:]
    if k == 1:
        return [hd(t) + hd(bs) + 3 + SIBLING] + inc(2 - SIBLING, t[1:]), bs[1:]
    if k == 2:
        return [hd(bs) + 2, hd(t) + 2] + inc(1, t[1:]), bs[1:]
    if k == 3:
        return t, [0] + inc(1, bs)
    if hd(bs) == 0:
        return [2 + k % 2] + inc(k // 2 - 1, t), [0] + inc(k // 2 - 1, bs[1:])
    return [hd(bs) + 3, k - 2] + inc(1, t), bs[1:]


def kind(gs, bs):
    """`kind` of lean/Few.lean."""
    return hd(gs) if hd(gs) < 4 else 6 if hd(bs) else 4 + gs[0] % 2


def history(x, turns):
    """The history up to the halt, or None."""
    s, h = ([x], []), []
    while len(h) < turns:
        h.append(kind(*s))
        s = turn(*s)
        if s is None:
            return tuple(h)
    return None


def main():
    what = sys.argv[1] if len(sys.argv) > 1 and sys.argv[1] != "sibling" else "bound"
    random.seed(1)
    if what == "pairs":
        ran = 0
        for _ in range(500):
            x = random.getrandbits(random.choice((8, 30, 300)))
            s, t = ([x], []), ([x + (1 << 900)], [])
            for _ in range(1000):
                assert all(len(a) == len(b) and all(p <= q for p, q in zip(a, b)) for a, b in zip(s, t)) and s[0] != t[0]
                if kind(*s) != kind(*t):
                    break
                s, t = turn(*s), turn(*t)
                ran += 1
        print(f"500 pairs in order for {ran} turns with the same history")
    elif what == "late":
        n = [len(h) for x in range(2 ** 12) if (h := history(x, 10 ** 4)) is not None]
        print("of 4,096:", [sum(x <= 10 ** i for x in n) for i in range(1, 5)])
        print("of 20,000:", sum(history(random.getrandbits(1000), 1000) is not None for _ in range(20000)))
    else:
        for m in (6, 10, 14, 16):
            for R in (0, 3, 9, 39):
                h = [y for x in range(2 ** m) if (y := history(x, R + 1)) is not None]
                assert len(h) == len(set(h)) < 8 ** (R + 1)
                print(f"m = {m}, R = {R}: {len(h)} halting, bound 8^{R + 1}")


if __name__ == "__main__":
    main()
