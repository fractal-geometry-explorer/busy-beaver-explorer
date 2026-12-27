#!/usr/bin/env python3
"""Which starts C(m, 0, 2) halt under DeepMind's map?  Checks lean/Few.lean and counts the halting m.

  bound   starts m < 2^e that halt within R + 1 turns against 8^(R + 1); no two of them have the same history
  pairs   random m against m + 6^j with the same history: the order `Ord` of lean/Few.lean at every turn
  late    of the m < 2^12, how many halt within 10, 100, 1,000 and 10,000 turns
"""
import random
import sys


def turn(m, k, b):
    """`turn` of lean/Few.lean: a whole sweep of DeepMind's map and the row after it.  None for a halt."""
    i, r = divmod(m, 3)
    if b <= i:
        return m - 3 * b + 1, 0, 2 * (k + 2 * b) + 2
    k, b = k + 2 * i, b - i
    if r and k == 0:
        return (0, 0, b + 2) if r == 1 else (0, 1, 0) if b == 1 else None
    if r == 2 and k == 1:
        return 0, 1, b
    x = 2 * k + (4 if r == 1 else 2)
    return (x + 1, 0, 2) if b == 1 else (x, 1, b - 2)


def kind(m, k, b):
    """`kind` of lean/Few.lean."""
    i, r = divmod(m, 3)
    if b <= i:
        return 0
    if m == 1 and k == 0 or m == 2 and k == 1:
        return 6
    if m == 2 and k == 0:
        return 5
    return 1 + r if b >= i + 2 else 5 if r == 2 else 4


def plain(m, k, b):
    """DeepMind's `next`, one row at a time."""
    if b == 0:
        return m + 1, 0, 2 * k + 2
    if m >= 3:
        return m - 3, k + 2, b - 1
    if m == 1 and k == 0:
        return 0, 0, b + 2
    if m == 2 and k < 2:
        return (0, 1, b) if k else (0, 1, 0) if b == 1 else None
    x = 2 * k + (4 if m == 1 else 2)
    return (x + 1, 0, 2) if b == 1 else (x, 1, b - 2)


def history(m, turns):
    """The history up to the halt, or None."""
    s, h = (m, 0, 2), []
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
            m = random.getrandbits(random.choice((6, 12, 40, 300)))
            s, t = (m, 0, 2), (m + 6 ** random.randrange(1, 200), 0, 2)
            while s and t and kind(*s) == kind(*t):
                s, t = turn(*s), turn(*t)
                assert s or t
                if not (s and t):
                    break
                assert s[0] < t[0] and s[1] == t[1] and s[2] >= t[2]
                ran += 1
        print(f"2,000 pairs in order for {ran} turns with the same history")
    elif what == "late":
        ends = [len(h) for m in range(2 ** 12) if (h := history(m, 10 ** 4)) is not None]
        print("halts:", [sum(x <= t for x in ends) for t in (10, 100, 1000, 10000)])
    else:
        for s in [(m, k, b) for m in range(40) for k in range(3) for b in range(20)]:
            t = s
            for _ in range(min(s[0] // 3, s[2]) + 1):
                t = plain(*t)
            assert t == turn(*s)
        for e in (6, 10, 14, 17):
            for R in (0, 3, 9, 39):
                h = [x for m in range(2 ** e) if (x := history(m, R + 1)) is not None]
                assert len(h) == len(set(h)) < 8 ** (R + 1)
                print(f"e = {e}, R = {R}: {len(h)} halting, bound 8^{R + 1}")


if __name__ == "__main__":
    main()
