"""Exact rational linear algebra for checking certificates.

The LP solver (HiGHS through scipy) is only a search tool. Every claim this package makes is re-checked here
with `fractions.Fraction`:

* `feasible_nonneg(A, b)`: find y >= 0 with A y = b exactly (phase-one simplex, Bland's rule), or None.
* `rationalize(x)`: turn a float vector into small rationals.

The systems that need checking are small (a Farkas certificate for one rule has a few dozen unknowns), so a
dense textbook simplex is fast enough.
"""
from fractions import Fraction
from math import gcd


def F(x):
    return x if isinstance(x, Fraction) else Fraction(x)


def rationalize(v, max_den=1000):
    """Round floats to nearby rationals with denominator <= max_den."""
    return [Fraction(x).limit_denominator(max_den) for x in v]


def lcm(a, b):
    return a * b // gcd(a, b)


def integerize(v):
    """Scale a rational vector by a positive factor so that it is integral with gcd 1."""
    d = 1
    for x in v:
        d = lcm(d, F(x).denominator)
    w = [int(F(x) * d) for x in v]
    g = 0
    for x in w:
        g = gcd(g, abs(x))
    if g > 1:
        w = [x // g for x in w]
    return w


def feasible_nonneg(A, b, max_iter=100000):
    """Exact phase-one simplex: return y >= 0 (list of Fractions) with A y = b, or None if infeasible.

    A: list of rows (each a list of numbers), b: list of numbers. Bland's rule, so it terminates.
    """
    m = len(A)
    n = len(A[0]) if m else 0
    if m == 0:
        return [Fraction(0)] * n
    # rows with b < 0 are negated so that the artificial basis is feasible
    T = []
    for i in range(m):
        row = [F(x) for x in A[i]]
        bi = F(b[i])
        if bi < 0:
            row = [-x for x in row]
            bi = -bi
        art = [Fraction(0)] * m
        art[i] = Fraction(1)
        T.append(row + art + [bi])
    N = n + m
    basis = [n + i for i in range(m)]
    # phase-one objective: minimise the sum of artificials. Reduced costs row:
    cost = [Fraction(0)] * (N + 1)
    for i in range(m):
        for j in range(N + 1):
            cost[j] -= T[i][j]
    for i in range(m):
        cost[n + i] += 1  # artificial columns have cost 1, cancel to 0 in the reduced row
    it = 0
    while True:
        it += 1
        if it > max_iter:
            raise RuntimeError("simplex iteration limit")
        # entering column: smallest index with negative reduced cost (Bland)
        e = -1
        for j in range(N):
            if cost[j] < 0:
                e = j
                break
        if e < 0:
            break
        # leaving row: minimum ratio, ties by smallest basis index
        r = -1
        best = None
        for i in range(m):
            if T[i][e] > 0:
                q = T[i][N] / T[i][e]
                if best is None or q < best or (q == best and basis[i] < basis[r]):
                    best, r = q, i
        if r < 0:
            raise RuntimeError("phase one unbounded (cannot happen)")
        piv = T[r][e]
        T[r] = [x / piv for x in T[r]]
        for i in range(m):
            if i != r and T[i][e] != 0:
                f = T[i][e]
                Ti, Tr = T[i], T[r]
                T[i] = [Ti[j] - f * Tr[j] for j in range(N + 1)]
        if cost[e] != 0:
            f = cost[e]
            cost = [cost[j] - f * T[r][j] for j in range(N + 1)]
        basis[r] = e
    if -cost[N] != 0:  # optimum of phase one is positive: infeasible
        return None
    y = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            y[basis[i]] = T[i][N]
    # final exact check
    for i in range(m):
        if sum(F(A[i][j]) * y[j] for j in range(n) if A[i][j] != 0) != F(b[i]):
            raise RuntimeError("exact check failed after simplex (bug)")
    return y


if __name__ == "__main__":
    # tiny self test: y1 + y2 = 3, y1 - y2 = 1 -> (2, 1); y1 + y2 = -1 -> infeasible
    assert feasible_nonneg([[1, 1], [1, -1]], [3, 1]) == [2, 1]
    assert feasible_nonneg([[1, 1]], [-1]) is None
    assert feasible_nonneg([[1, -1, 0], [0, 1, -1]], [0, 0]) is not None
    print("exact.py self test ok")
