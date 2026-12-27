#!/usr/bin/env python3
"""How many pairs (a, b) with even a lead to a halt?  Checks the counts against lean/Rare.lean.

  sum     the sum of 1/(P + R) over all sequences of moves in front of a special pair, all kinds and the halting ones
  sizes   special and halting pairs per size a + b, each start followed until it is 2^30 times larger
  bound   all pairs of the sizes N, ..., N + 2^k - 1 followed for k passes: the count of `meets` against 15 M + 10 2^k
"""
import sys
from collections import Counter

U, V = 0, 1
HALT = ("a-2", "a+4", "1")


def step(l, a, b):
    """The next event from an even a, or the name of the special pair (a, b)."""
    if b % 2:
        if a % 4 == 0:
            return str(b) if b <= 5 else (l, 3 * a // 2 + 8 + 2 * l, b - 5)
        return 1 - l, 3 * a // 2 + 5, b
    if b >= a + 6:
        return l, 3 * a + 6 + 2 * l, b - a - 3
    if b <= a - 4:
        return 1 - l, 3 * b + 4, a - b - 1
    return "a%+d" % (b - a)


def kind(l, a, b, passes, grow):
    """The first special pair within the given passes, or None."""
    top = (a + b) << grow
    for _ in range(passes):
        r = step(l, a, b)
        if isinstance(r, str):
            return r
        l, a, b = r
        if a + b > top:
            return None


def front(P, R, even):
    if even:
        return [(2 * P, 3 * R, False)]
    return [(2 * P, 3 * R, False), (P, P + 3 * R, True), (P + 3 * R, P, True)]


def line_sum(P, R, even, n=18):
    now, tot = Counter({(P, R, even): 1}), 0.0
    for _ in range(n):
        tot += (t := sum(c / (P + R) for (P, R, _), c in now.items()))
        new = Counter()
        for v, c in now.items():
            for w in front(*v):
                new[w] += c
        now = new
    return tot, t


def main():
    what = sys.argv[1] if len(sys.argv) > 1 else "bound"
    if what == "sum":
        (d, x), (f, y) = line_sum(2, 2, True), line_sum(4, 0, False)
        print(f"one diagonal {d:.4f}, one of b = 1, 3, 5: {f:.4f} (last terms {x:.1e}, {y:.1e})")
        print(f"all kinds {4 * d + 3 * f:.3f} (proved: at most 15), by a halting coincidence {2 * d:.3f}")
    elif what == "sizes":
        for l in (U, V):
            for N, M in ((100, 100), (400, 100), (1600, 60), (6400, 20)):
                C = Counter(kind(l, a, s - a, 10 ** 6, 30) for s in range(N, N + M) for a in range(2, s, 2))
                C.pop(None, None)
                print("UV"[l], f"sizes {N}..{N + M - 1}: halting {sum(C[h] for h in HALT) / M:.2f}, special {sum(C.values()) / M:.2f}",
                      {k: round(v / M, 2) for k, v in sorted(C.items())}, flush=True)
    else:
        for l in (U, V):
            for N in (0, 50, 300, 2000):
                for k in (3, 6, 9):
                    M = 1 << k
                    n = sum(kind(l, a, s - a, k, 10 ** 4) is not None for s in range(N, N + M) for a in range(2, s, 2))
                    assert n <= 15 * M + 10 * 2 ** k
                    print("UV"[l], f"N = {N}, k = {k}: {n} of {sum(max(0, (s - 1) // 2) for s in range(N, N + M))}, bound {25 * 2 ** k}")


if __name__ == "__main__":
    main()
