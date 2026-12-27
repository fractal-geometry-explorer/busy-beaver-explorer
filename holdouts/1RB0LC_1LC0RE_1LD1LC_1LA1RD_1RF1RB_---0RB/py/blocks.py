"""How the last block can shrink: a halt of 1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB needs seven blocks or more.

Era map: `era.py`. R = [R0, ..., R(n-1)], n blocks, W = sum(R_i + 1). An era whose scan crosses j blocks (R0 even,
R1..R(j-1) odd, Rj even; for j = 0: R0 odd) is an affine map that depends only on (n, j). In the coordinates
  a_0 = R0 - 4,  a_i = R_i - 7 - a_(i-1)/2   (c = a_(n-1) is the conserved quantity)
its matrix has no negative entry except in the last row, where c -> c, -c/2 or c/4 plus a constant.
An era with j = n-1 ('end pass') is the only one that shortens the last block.

  python3 blocks.py [N]    N = 6 (default): all checks for lists of at most N blocks (N = 7: offsets not bounded)
"""
import random
import sys
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import log2

import era


def coords(R):
    a = [F(R[0] - 4)]
    for r in R[1:]:
        a.append(r - 7 - a[-1] / 2)
    return a


def sample(n, j, rng, scale=1 << 20):
    """random list with n blocks whose scan crosses exactly j of them"""
    R = [2 * rng.randrange(scale, 2 * scale) for _ in range(n)]
    for i in range(n):
        odd = 1 if 1 <= i < j else 0 if i == j else rng.randrange(2)
        R[i] += odd
    R[0] = R[0] // 2 * 2 + (1 if j == 0 else 0)
    return R


def affine(n, j):
    """matrix M and constant k with coords(next R) = M coords(R) + k, checked on 200 random lists"""
    rng = random.Random(n * 100 + j)
    f = lambda R: coords(era.nxt_rl(R))
    B = sample(n, j, rng)
    a0, y0 = coords(B), f(B)
    m = len(y0)
    E = [None] * n
    for i in reversed(range(n)):
        R = list(B)
        R[i] += 1024
        da = [p - q for p, q in zip(coords(R), a0)]
        v = [p - q for p, q in zip(f(R), y0)]
        for l in range(i + 1, n):
            v = [p - da[l] * q for p, q in zip(v, E[l])]
        E[i] = [p / da[i] for p in v]
    M = [[E[i][t] for i in range(n)] for t in range(m)]
    k = [y0[t] - sum(M[t][i] * a0[i] for i in range(n)) for t in range(m)]
    for _ in range(200):
        R = sample(n, j, rng)
        a = coords(R)
        assert f(R) == [sum(p * q for p, q in zip(r, a)) + c for r, c in zip(M, k)]
    assert all(x >= 0 for r in M[:-1] for x in r)
    assert all(x == 0 for x in M[-1][:-1]) and M[-1][-1] in (1, F(-1, 2), F(1, 4))
    return M, k


def no_two_end_passes(nmax):
    """With W = 0 mod 4 an end pass is never followed by an end pass (lists mod 8, all parities)."""
    for n in range(2, nmax + 1):
        for low in product(range(4), repeat=n):
            if (sum(low) + n) % 4 or low[0] % 2 or low[-1] % 2 or any(x % 2 == 0 for x in low[1:-1]):
                continue
            R2 = era.nxt_rl([x + 64 for x in low])
            assert len(R2) == n + 1
            again = R2[0] % 2 == 0 and R2[-1] % 2 == 0 and all(x % 2 for x in R2[1:-1])
            # the parities of R2 depend on low mod 4 only
            assert n == 2 or not again, low


def main(N):
    A = {(n, j): affine(n, j) for n in range(2, N + 1) for j in range(n)}
    print("era maps affine and positive for every (n, j), n <=", N)
    no_two_end_passes(N + 1)
    print("no two end passes in a row from three or more blocks (W = 0 mod 4), n <=", N + 1)

    # c lies in a fixed coset of 2^-(n-1) Z for each n
    frac = {}
    for n in range(2, N + 2):
        rng = random.Random(n)
        s = {coords([rng.randrange(1000) for _ in range(n)])[-1] % F(1, 2 ** (n - 1)) for _ in range(50)}
        assert len(s) == 1
        frac[n] = s.pop()
    ok = lambda n, c: c % F(1, 2 ** (n - 1)) == frac[n]

    # states (n, c, last era was an end pass), from the two-block list C0(k) (c = -7), with lower bounds for all a_i
    st = (2, F(-7), 0)
    low = {st: [F(1), F(-7)]}
    edges, todo = [], [st]
    while todo:
        s = todo.pop()
        n, c, p = s
        for j in range(n):
            M, k = A[n, j]
            if (p and j == n - 1) or len(M) > N:
                continue
            d = M[-1][-1] * c + k[-1]
            if not ok(len(M), d):
                continue
            t = (len(M), d, int(n >= 3 and j == n - 1))
            edges.append((s, j, t))
            if t not in low:
                low[t] = None
                todo.append(t)
    changed, rounds = True, 0
    while changed:
        changed, rounds = False, rounds + 1
        for s, j, t in edges:
            if low[s] is None:
                continue
            M, k = A[s[0], j]
            v = [sum(p * q for p, q in zip(r, low[s])) + c for r, c in zip(M, k)]
            v = [F(x * 16 // 1, 16) for x in v[:-1]] + [t[1]]
            v[0] = max(v[0], F(0))                       # R0 >= 4
            if len(v) > 2:
                v[-2] = max(v[-2], -14 - 2 * t[1])       # the last block has R >= 0
            w = v if low[t] is None else [min(x, y) for x, y in zip(low[t], v)]
            if w != low[t]:
                low[t], changed = w, True
        if rounds > 300 or any(x and min(x) < -10 ** 6 for x in low.values()):
            sys.exit("offsets not bounded for N = %d" % N)
    print("%d states, %d transitions; every a_i (i < n-1) stays >= %s; c in [%s, %s]" % (
        len(low), len(edges), float(min(min(x[:-1]) for x in low.values())),
        float(min(s[1] for s in low)), float(max(s[1] for s in low))))

    # chains: rho_k = the last k blocks. Eras with j <= n-k-3 do not touch them; other eras than end passes refresh them
    bits, chains = log2(3), []
    for k in range(1, N - 1):
        for (n, j), (M, _) in A.items():
            if n - 1 < k:
                continue
            col = lambda i, rows: sum(M[t][i] for t in rows)
            m = len(M)
            if j == n - 1:
                assert all(col(i, range(m - 1 - k, m - 1)) >= F(1, 2) for i in range(n - 1 - k, n - 1))
            elif j <= n - k - 3:
                R = sample(n, j, random.Random(k))
                assert era.nxt_rl(R)[-k:] == R[-k:]
            elif m - 1 >= k and n - 1 > k:
                assert all(col(i, range(m - 1 - k, m - 1)) >= F(1, 2) for i in range(n - 2 - k, n - 1))

        @lru_cache(None)
        def chain(s):
            n, c, p = s
            if n <= k + 1:
                return 0
            best = 0
            for j in list(range(0, n - k - 2)) + ([] if p else [n - 1]):
                M, kk = A[n, j]
                d = M[-1][-1] * c + kk[-1]
                if len(M) <= N and ok(len(M), d):
                    best = max(best, chain((len(M), d, int(j == n - 1))) + (j == n - 1))
            return best
        f = max(chain(s) for s in low)
        for n, c, p in low:                               # entering from a list with exactly k + 1 blocks
            M, kk = A[n, n - 1]
            if n == k + 1 and n < N and not p and ok(n + 1, M[-1][-1] * c + kk[-1]):
                f = max(f, 1 + chain((n + 1, M[-1][-1] * c + kk[-1], 1)))
        chains.append(f)
        bits += f + log2(6)
    print("most end passes without a refresh of the last k blocks, k = 1..%d: %s" % (N - 2, chains))
    print("=> with at most %d blocks the last block is at least W / 2^%.1f minus a constant" % (N, bits))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 6)
