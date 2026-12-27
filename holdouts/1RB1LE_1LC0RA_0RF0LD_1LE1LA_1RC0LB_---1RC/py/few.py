#!/usr/bin/env python3
"""Which starts A 2 b halt under DeepMind's map `DM.next`?  Checks lean/Few.lean and counts the halting b.

  bound   starts b with b + 6 < 2^m that halt within R + 1 rounds against (3 (m + 2 R) + 1)^(R + 1); no two of them have the same history
  sizes   for b in [2^j, 2^(j+1)), each start followed until the size is 2^20 times larger: how many halt
  growth  bits gained and moves made in 2,000 rounds from random starts of 2,000 bits

A state is (a, b, c) for B a b c and (a, b, None) for A a b.  A round is a row of doublings (a < b) and the move after it.
"""
import random
import sys


def turn(a, b, c):
    """`next` of lean/DMMap.lean, or None for a halt."""
    if a < b:
        return 2 * a + 2, b - a - 1, c
    if c is None:
        if a == b:
            return None
        return (a - b + 1, 2 * b + 2, None) if (a - b) % 2 else (2, a - b - 1, b + 1)
    return 2, 4 * a + 2 * c + 6 if a == b else 2 * a + 2 * c + 2, None


def kind(a, b, c):
    """`kind` of lean/Few.lean."""
    return 0 if a == b else 1 + (a - b) % 2 if c is None else 1


def history(b, rounds, top=1 << 10 ** 6):
    """(history up to the halt or None, last state, number of moves)."""
    s, h, n = (2, b, None), [], 0
    while len(h) < rounds and s[0] + s[1] < top:
        r = 0
        while s[0] < s[1]:
            s, r = turn(*s), r + 1
        h.append((r, kind(*s)))
        t, n = turn(*s), n + r + 1
        if t is None:
            return tuple(h), s, n
        s = t
    return None, s, n


def main():
    what = sys.argv[1] if len(sys.argv) > 1 else "bound"
    if what == "sizes":
        print("halts:", [sum(history(b, 10 ** 9, b << 20)[0] is not None for b in range(2 ** j, 2 ** (j + 1))) for j in range(2, 14)])
    elif what == "growth":
        random.seed(1)
        bits = moves = 0
        for _ in range(100):
            _, s, n = history(random.getrandbits(2000) | 1 << 2000, 2000)
            bits += (s[0] + s[1] + 2 * (s[2] or 0)).bit_length() - 2001
            moves += n
        print(f"2,001 bits, 2,000 rounds: {bits / 100:.1f} bits gained and {moves / 100:.0f} moves on average")
    else:
        for m in (6, 10, 14, 17):
            for R in (0, 2, 9, 39):
                h = [x for b in range(2 ** m - 6) if (x := history(b, R + 1)[0]) is not None]
                assert len(h) == len(set(h)) < (3 * (m + 2 * R) + 1) ** (R + 1)
                print(f"m = {m}, R = {R}: {len(h)} halting, bound {(3 * (m + 2 * R) + 1) ** (R + 1):.3g}")


if __name__ == "__main__":
    main()
