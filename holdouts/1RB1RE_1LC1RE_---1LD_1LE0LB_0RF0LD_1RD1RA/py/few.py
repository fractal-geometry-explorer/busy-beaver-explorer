#!/usr/bin/env python3
"""Which single blocks A [a] stop on the phase map?  Checks the kinds of lean/Few.lean and counts the stopping a.

  bound   starts a < 2^m that stop within R + 1 phases against 16^(R + 1); no two of them have the same history
  pairs   random a against a + 2^3000 for 600 phases: the same shapes, the constants of `K` and no others, in the lists at the left end
  sizes   for a in [2^j, 2^(j+1)), each start followed until the size is 2^30 times larger: how many meet a halt, and how many a shape that the
          map steps raw
  growth  phases, rounds and bits gained from random large starts

The map is tools/sweep/maps/m_1RB1RE_1LC1RE_ZZZ1LD_1LE0LB_0RF0LD_1RD1RA.py, which follows lean/Map.lean case for case.
"""
import collections
import importlib
import os
import random
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../tools/sweep"))
from maps._common import Stuck  # noqa: E402

phase = importlib.import_module("maps.m_1RB1RE_1LC1RE_ZZZ1LD_1LE0LB_0RF0LD_1RD1RA").step


def turn(s):
    """(next state or None, raw?)."""
    try:
        return phase(s)[0], False
    except Stuck:
        return None, True


def sm(n, x):
    return x if x < n else n + x % 2


def kind(s):
    """`kind` of lean/Few.lean."""
    if s[0] == "A":
        return sm(4, s[1])
    if s[0] == "F" or (s[0] == "R" and s[1] == 0):
        return 0
    if s[0] == "T":
        if s[2] != 1:
            return min(s[2], 1)
        return 2 + min(s[3], 2) if s[1] > 1 else 2
    n, g, x = s[1], s[3], s[2 + 2 * s[1]]
    if s[0] == "B":
        return g if g < 2 else 2 + sm(6, x)
    if s[0] == "R":
        return 1 if g == 0 else 2 if x == 0 else 3 if 0 in s[3 + 2 * n:] else 4
    if g:
        return sm(4, x)
    return 7 + sm(6, x) if n > 1 and s[5] else 6


def history(a, phases, top):
    """(history, raw?) up to the stop, or (None, last state)."""
    s, h = ("A", a), []
    while len(h) < phases and (s[0] != "A" or sum(s[1:]) < top):
        h.append(kind(s))
        assert h[-1] < 15
        t, raw = turn(s)
        if t is None:
            return tuple(h), raw
        s = t
    return None, s


def pairs():
    random.seed(1)
    seen = collections.Counter()
    for _ in range(300):
        a = random.getrandbits(2000)
        s, t = ("A", a), ("A", a + (1 << 3000))
        for _ in range(600):
            assert s[0] == t[0] and len(s) == len(t) and kind(s) == kind(t) and all(x <= y for x, y in zip(s[1:], t[1:]))
            if s[0] == "A":
                same = [x == y for x, y in zip(s[1:], t[1:])]
                assert not same[0] and not same[-1] and not any(p and q for p, q in zip(same, same[1:]))
                for i, e in enumerate(same):
                    if e:
                        c, n = s[1 + i], len(same) - 1 - i
                        assert (c, n) == (0, 1) and s[-1] % 2 == t[-1] % 2 == 0 or c == 2 and n >= 3 or c == 3 and n >= 2
                        seen[c] += 1
            s, t = turn(s)[0], turn(t)[0]
    print("300 pairs, 600 phases each: in order; constants at the left end:", dict(sorted(seen.items())))


def main():
    what = sys.argv[1] if len(sys.argv) > 1 else "bound"
    if what == "pairs":
        pairs()
    elif what == "sizes":
        halt, raw = [], []
        for j in range(2, 15):
            ends = [r for a in range(2 ** j, 2 ** (j + 1)) for h, r in [history(a, 10 ** 9, a << 30)] if h is not None]
            halt.append(ends.count(False))
            raw.append(ends.count(True))
        print("halts:", halt)
        print("raw shapes:", raw)
    elif what == "growth":
        random.seed(1)
        rounds = bits = 0
        for _ in range(200):
            s = ("A", random.getrandbits(1000) | 1 << 1000)
            for _ in range(2000):
                rounds += s[0] == "A"
                s = turn(s)[0]
            while s[0] != "A":
                s = turn(s)[0]
            bits += sum(s[1:]).bit_length() - 1001
        print(f"1,000 bits, 2,000 phases: {rounds / 200:.1f} rounds and {bits / 200:.1f} bits gained on average")
    else:
        for m in (6, 10, 13, 16):
            for R in (0, 2, 9, 39):
                h = [x for a in range(2 ** m) if (x := history(a, R + 1, 2 ** 999)[0]) is not None]
                assert len(h) == len(set(h)) < 16 ** (R + 1)
                print(f"m = {m}, R = {R}: {len(h)} stopping, bound 16^{R + 1}")


if __name__ == "__main__":
    main()
