#!/usr/bin/env python3
"""Why the round map F has long runs of rounds with k even (README, "Long even runs come from one number").

For odd X = 2m + 1 a round changes m from its low end: G drops the low bits of m and subtracts a number V made from them, and
then one new 1 is put far above.  Behind a long gap of 0s the low part of m goes below 0, so what the next rounds see is a
negative integer (written with 1s as far as the gap reaches).  G on the negative integers can be studied by itself.

  evenruns.py rounds            G against F25.py's F, 3,000 rounds of both orbits
  evenruns.py cycles N STEPS    -1 .. -N under G: which cycles do they end in?
  evenruns.py before N          which negative integers down to -N does G send to -7?
"""
import os, sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from F25 import F


def G(m):
    """(k, new m), without the new top bit; m may be negative.  None if m runs out of 1s (a halt)"""
    D = k = 0
    while m:
        i = (m & -m).bit_length() - 1
        m >>= i + 1
        D += (2 << i) - 1
        if i % 2 == 0:
            return k + i // 2, m - ((2 * D + 1) << 5 * (i // 2))
        D = (2 * D + 1) << 5 * (i // 2) + 4
        k += (i + 1) // 2


def rounds():
    for L, X in ((8, 145), (1, 3)):
        n = 0
        for t in range(3000):
            L2, X2 = F(L, X)
            if X % 2 and G(X >> 1):
                k, m = G(X >> 1)
                if L2 == L + 5 * k + 3:  # the ordinary round; the first few rounds can run out of digits
                    assert X2 == 2 * (m + (1 << L2 - 1)) + 1, t
                    n += 1
            L, X = L2, X2
        print(f'{n} of 3000 rounds are ordinary, G agrees with F in all of them')


def cycles(N, steps):
    end, ks, where = Counter(), {}, {}
    for n in range(1, N + 1):
        m, path, out = -n, {}, []
        while m not in path and m not in where and len(path) < steps:
            path[m] = len(path)
            k, m = G(m)
            out.append(k)
        if m in where:
            c = where[m]
        elif m in path:
            c = max(x for x in path if path[x] >= path[m])
            ks[c] = out[path[m]:]
        else:
            c = None
        if c is not None:
            where.update(dict.fromkeys(path, c))
        end[c] += 1
    for c, n in end.most_common():
        print(f'{n} end in the cycle of {c}: k = {" ".join(map(str, ks[c]))}' if c else f'{n} not settled after {steps} rounds')


if __name__ == '__main__':
    a = sys.argv[1:] or ['']
    if a[0] == 'rounds':
        rounds()
    elif a[0] == 'cycles':
        cycles(int(a[1]), int(a[2]))
    elif a[0] == 'before':
        print([-n for n in range(1, int(a[1]) + 1) if G(-n)[1] == -7])
    else:
        sys.exit(__doc__)
