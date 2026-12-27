#!/usr/bin/env python3
"""How many block lengths t lead to a halt?  The reset map G of lean/ClosedMap.lean, against the bound of lean/Few.lean.

  few.py [K]    for t in [2^k, 2^(k+1)), k <= K (default 15): the lengths that halt before they are 2^30 times larger; the most lengths
                before one length; and the lengths t < 2^m that halt within R + 1 resets against 2 (m + 2R) (2^(R+1) - 1)   (a few s)
"""
import sys
from collections import Counter


def G(t):
    if t % 2 == 0:
        return 3 * (t // 2) + 1 + 2 * (t // 2 % 2)
    e, s = (t + 11) // 2, 0
    while e + s + 2 > 2 ** (s + 3):
        s += 1
    P, B = e + s, 2 ** (s + 2)
    if P == B:
        return None
    if P + 2 == 2 * B:
        return 6 * B + s - 5 + 2 * (s % 2)
    return P + 2 * B - 7 + 2 * (P % 2)


def main():
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 15
    t, run = 44, []
    for _ in range(12):
        run.append(t)
        t = G(t)
    assert run == [44, 67, 99, 115, 190, 288, 433, 478, 720, 1081, 1572, 2359]
    before = Counter(G(t) for t in range(6, 2 << K))
    before.pop(None)
    low = Counter(n for y, n in before.items() if y < 2 << K)
    print("numbers with 1, 2, 3 numbers before them:", [low[i] for i in (1, 2, 3)], "none have more:", max(low) <= 3)
    first, per = [], []
    for k in range(3, K + 1):
        n = 0
        for t in range(1 << k, 2 << k):
            x, i = t, 0
            while x and x >> (k + 30) == 0:
                x, i = G(x), i + 1
            if x is None:
                n += 1
                first.append((t, i - 1))
        per.append(n)
    print(f"halting lengths for k = 3 .. {K}:", per)
    for m in range(4, K + 2):
        for R in range(12):
            assert sum(t < 1 << m and i <= R for t, i in first) <= 2 * (m + 2 * R) * (2 ** (R + 1) - 1)


if __name__ == "__main__":
    main()
