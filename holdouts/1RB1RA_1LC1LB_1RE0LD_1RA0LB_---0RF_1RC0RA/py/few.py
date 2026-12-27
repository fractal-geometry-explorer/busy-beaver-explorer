#!/usr/bin/env python3
"""Which starts with one block of x ones, `s [] x []`, halt under the map G?  Checks the kinds of lean/Few.lean and counts the halting x.

  bound   starts x < 2^m that halt within R + 1 turns against 8^(R + 1); no two of them have the same history
  pairs   random x against x + 2^900 for 1,000 turns with the same history: the order `Ord` of lean/Few.lean
  late    how many of the x < 2^12 halt within 10, 100, 1,000 and 10,000 turns, and how many of 20,000 random x of 1,000 bits within 1,000
"""
import random
import sys


def hd(s):
    return s[0] if s else 0


def inc(j, s):
    return [hd(s) + j] + s[1:]


def turn(st, fs, b, r):
    """G of lean/Map.lean, or None for a halt."""
    if st == "e":
        if b == 0:
            return None
        j = (b - 1) // 2
        return ("e", [2] + inc(j, fs), hd(r) + j, r[1:]) if b % 2 else ("s", inc(j, fs), hd(r) + j + 3, r[1:])
    if not fs:
        return "e", [1], b + 1, r
    f, t = fs[0], fs[1:]
    if f == 0:
        return "e", inc(1, t), b + 1, r
    if f == 1:
        return "s", t[1:], hd(t) + b + 3, r
    return "s", t, f - 2, [b + 1] + r


def kind(st, fs, b, r):
    """`kind` of lean/Few.lean."""
    if st == "e":
        return 1 + b % 2 if b else 0
    return 3 if not fs else 4 + fs[0] if fs[0] < 2 else 6


def history(x, turns):
    """The history up to the halt, or None."""
    s, h = ("s", [], x, []), []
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
        for _ in range(500):
            x = random.getrandbits(random.choice((8, 30, 300)))
            s, t = ("s", [], x, []), ("s", [], x + (1 << 900), [])
            for _ in range(1000):
                assert s[0] == t[0] and len(s[1]) == len(t[1]) and len(s[3]) == len(t[3])
                new = s[0] == "e"
                assert not new or s[1] == t[1] == [1] or s[1][0] == t[1][0] == 2 and len(s[1]) > 1
                assert s[2] < t[2] and all(p < q for p, q in zip(s[1][new:] + s[3], t[1][new:] + t[3]))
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
