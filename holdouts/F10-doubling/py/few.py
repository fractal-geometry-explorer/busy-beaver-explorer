#!/usr/bin/env python3
"""Few starting lists lead to a halt: the counts behind lean/Few.lean.

A state (l, a, m, ys) is the frame hv l a m 0 ys of the list map: the block of m ones is halved next, a is the block on its
left, l are the blocks further left, ys the blocks already done.  A turn is one halving.

  bound   compares the turn with listmap.nxt, and counts, for several fixed lists A and B, the x < 2^12 whose record
          A + [x + 2] + B leads to a halt within R + 1 halvings, against 4^(R + 1)
  pairs   pairs of starts x < z with the same history: the order `Ord` of lean/Few.lean holds at every turn, and not both halt
  late    how many x < 2^12 lead from the record [x + 2, 1] to a halt within 10, 100, 1,000 and 10,000 halvings
"""
import random
import sys

from listmap import bump, lead1, nxt


def opn(rec):
    """The first halving after a record; None if all blocks are single ones."""
    k, rest = lead1(rec)
    if not rest or rest[0] < 2:
        return None
    return rest[2:], rest[1] if len(rest) > 1 else 0, rest[0] - 2, [1] * k


def turn(s):
    l, a, m, ys = s
    k = m // 2
    if m % 2 == 0:
        return opn(ys[::-1] + [k + 1, a + k + 2] + bump(l))
    if a + k == 0:
        return None
    return l[1:], l[0] if l else 0, a + k - 1, [k + 2] + ys


def kind(s):
    return 0 if s[2] % 2 else 1 if s[2] == 0 else 2


def le(u, v):
    return len(u) == len(v) and all(1 <= x <= y and (y == 1 or x >= 2) for x, y in zip(u, v))


def before(s, t):
    return ((s[1] >= 1 or not s[0]) and le(s[0], t[0]) and s[1] <= t[1] and s[2] <= t[2] and le(s[3], t[3])
            and (s[0] != t[0] or s[1] < t[1] or s[2] < t[2]))


def halt_turn(rec, most):
    s = opn(rec)
    for k in range(1, most + 1):
        s = turn(s)
        if s is None:
            return k
    return None


LISTS = [([], [1]), ([], []), ([4], [3, 7]), ([1, 1, 5], [9]), ([2, 6, 3], [1, 40, 2])]


def bound():
    n = 0
    for A, B in LISTS:
        for x in range(200):
            s = opn(A + [x + 2] + B)
            for _ in range(60):
                f, want = ("hv", s[0], s[1], s[2], 0, s[3]), turn(s)
                f = nxt(f)
                while f is not None and not (f[0] == "hv" and f[4] == 0):
                    f = nxt(f)
                assert f == (want and ("hv", want[0], want[1], want[2], 0, want[3])), s
                n += 1
                if want is None:
                    break
                s = want
    print(f"{n} turns agree with the list map")
    for A, B in LISTS:
        t = [halt_turn(A + [x + 2] + B, 8) for x in range(2**12)]
        row = [sum(1 for k in t if k is not None and k <= R + 1) for R in range(8)]
        assert all(c < 4**(R + 1) for R, c in enumerate(row))
        print(f"A = {A}, B = {B}: halts within 1..8 halvings", row)


def pairs():
    random.seed(1)
    n = both = 0
    for _ in range(4000):
        A, B = random.choice(LISTS)
        x = random.randrange(2**12)
        z = x + 2**random.randrange(1, 12)
        s, t = opn(A + [x + 2] + B), opn(A + [z + 2] + B)
        while s is not None and t is not None:
            assert before(s, t), (s, t)
            n += 1
            if kind(s) != kind(t):
                break
            s, t = turn(s), turn(t)
            both += s is None and t is None
    assert both == 0
    print(f"{n} pairs of states with the same history: all in order, none halts twice")


def late():
    t = [halt_turn([x + 2, 1], 10000) for x in range(2**12)]
    print("halts of 4,096 starts within 10, 100, 1,000, 10,000 halvings:",
          [sum(1 for k in t if k is not None and k <= m) for m in (10, 100, 1000, 10000)])


if __name__ == "__main__":
    {"bound": bound, "pairs": pairs, "late": late}[sys.argv[1] if len(sys.argv) > 1 else "bound"]()
