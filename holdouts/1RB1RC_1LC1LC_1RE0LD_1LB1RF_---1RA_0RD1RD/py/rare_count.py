#!/usr/bin/env python3
"""How many pairs lead to a halt, for the three subtract-and-triple machines?  Checks the counts against their lean/Rare.lean.

  sum     the sum of 1/(P + R) over all sequences of moves in front of one halting line of step (1, 1), and what it predicts
  sizes   halting pairs per size, each start followed until it is 2^30 times larger
  bound   all pairs of the sizes N, ..., N + 2^k - 1 followed for k rounds, against 8 * 2^k (two machines) and 10 * 2^k (the third)

twin:  1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD (u, v), and 1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE with u = j, v = i
third: 1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA (c, a), tag = c odd
"""
import sys
from collections import Counter


def twin(q, u, v):
    if u in (v, v + 1):
        return None
    if u < v:
        return q, 3 * u + 2 + q, v - u - 1
    return 1 - q, 3 * v + 3 + 2 * q, u - v - 2


def third(odd, c, a):
    if odd:
        if c + 5 <= a:
            return 1, 3 * c + 6, a - c - 1
        return None if c < a else (0, 3 * a, c - a + 3)
    if c <= a + 8:
        return 0, 3 * c - 6, a + 12 - c
    return None if c <= a + 12 else (1, 3 * a + 27, c - a - 10)


def starts(f, tag, s):
    if f is twin:
        return ((u, s - u) for u in range(s + 1))
    return ((s - a, a) for a in range(4, s - 5, 2) if (s - a) % 2 == tag)


def halts(f, state, rounds, grow):
    top = (state[1] + state[2]) << grow
    for _ in range(rounds):
        state = f(*state)
        if state is None:
            return True
        if state[1] + state[2] > top:
            return False
    return False


def line_sum(P, R, n=20):
    now, tot = Counter({(P, R): 1}), 0.0
    for _ in range(n):
        tot += sum(c / (P + R) for (P, R), c in now.items())
        new = Counter()
        for (P, R), c in now.items():
            new[P, P + 3 * R] += c
            new[P + 3 * R, P] += c
        now = new
    return tot


def main():
    what = sys.argv[1] if len(sys.argv) > 1 else "bound"
    if what == "sum":
        t = line_sum(1, 1)
        print(f"one line of step (1, 1): {t:.3f} (proved: at most 3)")
        print(f"expected halting pairs per size: {2 * t:.2f} for each of the three machines")
        return
    for f, factor in ((twin, 8), (third, 10)):
        if what == "sizes":
            for N, M in ((100, 100), (400, 100), (1600, 60), (6400, 20)):
                n = [sum(halts(f, (t, x, y), 10 ** 6, 30) for s in range(N, N + M) for x, y in starts(f, t, s)) / M for t in (0, 1)]
                print(f.__name__, f"sizes {N}..{N + M - 1}: halting pairs per size", *(["%.2f, %.2f" % tuple(n)] if f is twin else ["%.2f" % sum(n)]),
                      flush=True)
        else:
            for N in (0, 50, 300, 2000):
                for k in (3, 6, 9):
                    n = [sum(halts(f, (t, x, y), k, 10 ** 4) for s in range(N, N + 2 ** k) for x, y in starts(f, t, s)) for t in (0, 1)]
                    n = max(n) if f is twin else sum(n)
                    assert n <= factor * 2 ** k
                    print(f.__name__, f"N = {N}, k = {k}: {n}, bound {factor * 2 ** k}")


if __name__ == "__main__":
    main()
