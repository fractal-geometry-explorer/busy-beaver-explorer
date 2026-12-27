"""How many pairs (p, r) halt, by counting, against `count` and `rare` in lean/Rare.lean.

    python3 count_pairs.py bound     # all pairs with N <= p + r < N + 2^k, followed for k steps: at most 10 * 2^k halt
    python3 count_pairs.py all       # halting pairs per size p + r, each pair followed until its size is 2^20 times larger
    python3 count_pairs.py sum       # the sum of 1/(a + b) over all sequences of moves: the expected number per size
"""
import sys


def f(p, r):
    if r >= p + 2:
        return 2 * p + 2, r - p - 1
    if r == p + 1:
        return None
    if r == p:
        return 2, 4 * p + 1
    return p - r, 4 * r + 2


def fate(p, r, steps=None, size=None):
    """(halts, met a pair (p, p) first)"""
    eq = False
    k = 0
    while (steps is None or k < steps) and (size is None or p + r < size):
        eq |= p == r
        o = f(p, r)
        if o is None:
            return True, eq
        p, r = o
        k += 1
    return False, eq


def bound():
    for N in (16, 64, 256, 1024):
        for k in (2, 4, 6, 8):
            M = 2**k
            o = [fate(p, s - p, steps=k) for s in range(N, N + M) for p in range(s + 1)]
            h, d, e = (sum(x) for x in ((x[0] for x in o), (x[0] and not x[1] for x in o), (x[1] for x in o)))
            assert h <= 10 * M and d < 5 * M and e < 5 * M
            print(f"N={N} k={k}: {h} of {len(o)} pairs halt, bound {10 * M}; without a pair (p, p) before: {d}; meet (p, p): {e}; bound {5 * M}")


def every():
    for N in (64, 256, 1024, 2048):
        M = N // 4
        o = [fate(p, s - p, size=N << 20) for s in range(N, N + M) for p in range(s + 1)]
        print(f"sizes {N} to {N + M - 1}: {sum(x[0] for x in o) / M:.2f} halting pairs per size, {sum(x[0] and not x[1] for x in o) / M:.2f} without a pair (p, p) before")


def total(depth=22):
    level, t = [(1, 1)], 0.0
    for j in range(depth):
        x = sum(1 / (a + b) for a, b in level)
        t += x
        level = [y for a, b in level for y in ((2 * a + b, b), (a, a + 4 * b))] if j + 1 < depth else level
    print(f"sum over fewer than {depth} moves: {t:.4f}; last level {x:.4f}")


if __name__ == "__main__":
    {"all": every, "sum": total}.get(sys.argv[1] if len(sys.argv) > 1 else "", bound)()
