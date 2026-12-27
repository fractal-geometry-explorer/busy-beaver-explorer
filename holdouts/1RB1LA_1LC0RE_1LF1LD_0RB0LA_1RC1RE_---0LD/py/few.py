#!/usr/bin/env python3
"""How many starts reach a halting power?  Doucette's map for five machines (their G in lean/Doucette.lean, F in lean/Collatz.lean).

  few.py [K]    for the starts D in [2^k, 2^(k+1)), k <= K (default 13): how many halt before they are 2^30 times larger, and how
                many halt within R rounds, against the proved bound (C (k + 1 + g R) + 1)^(R + 1)   (10 s for K = 13)
"""
import sys


def split(b, D):
    v = 0
    while D % b == 0:
        D //= b
        v += 1
    return v, D


def f101957(D, r):
    v, a = split(2, D)
    return None if a == 1 else (D + v + 3 * (a // 2), 0)


def f31371(D, r):
    v, a = split(2, D)
    return None if a == 1 else (D + v + 3, 0) if a == 3 else (D + a // 2 + v, 0)


def f53489(D, r):
    v, a = split(2, D)
    if a == 1:
        return None
    if a == 3:
        return D + v + r + 1, 2 if (D + v + r) % 2 == 0 else 1
    return D + a // 2 + v + r, 1


def f144815(D, r):
    v, a = split(2, D)
    if a == 1:
        return None
    if a == 3 and v % 2 == 0 and v:
        return (3 * D + 3 * v + 10) // 2, 0
    return D + a // 2 + v + 2, 0


def f86694(D, r):
    v, a = split(3, D)
    if a == 1:
        return [(D + v + r, 2), None, (D + v + r + 2, 1)][(v + r) % 3]
    return D + a // 3 + v + r + a % 3 + 1, 1


# machine, map, values of r, C, g, the first numbers of the run from blank tape
MAPS = [
    ("1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD", f101957, (0,), 1, 2, [6]),
    ("1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE", f31371, (0,), 2, 1, [5, 7, 10, 13, 19, 28, 33, 49, 73, 109]),
    ("1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC", f53489, (1, 2), 4, 1, [5, 9, 14, 19]),
    ("1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB", f144815, (0,), 2, 1, [6, 10, 15, 24, 30, 40, 47, 72, 81, 123]),
    ("1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB", f86694, (1, 2), 4, 1, [4, 8, 14, 22]),
]


def main():
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    for name, f, rs, C, g, first in MAPS:
        x = (first[0], 2 if f is f53489 else 1 if f is f86694 else 0)
        for D in first:
            assert x[0] == D
            x = f(*x)
        row = []
        for k in range(3, K + 1):
            n, early = 0, [0] * 4
            for D in range(1 << k, 2 << k):
                for r in rs:
                    x, i = (D, r), 0
                    while x and x[0] >> (k + 30) == 0:
                        x, i = f(*x), i + 1
                    if x is None:
                        n += 1
                        for R in range(i - 1, 4):
                            early[R] += 1
            for R in range(4):
                assert early[R] < (C * (k + 1 + g * R) + 1) ** (R + 1)
            row.append(n)
        print(name, "halting starts for k = 3 ..", K, ":", row, flush=True)


if __name__ == "__main__":
    main()
