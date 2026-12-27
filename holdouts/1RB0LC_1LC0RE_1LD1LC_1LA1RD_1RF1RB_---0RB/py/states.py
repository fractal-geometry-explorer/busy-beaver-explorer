"""Trips between two-block tapes as symbolic states: every block is g + k*z (z a free 2-adic integer), scaled so that the
first block with an odd slope is z itself. A state is remembered by its entries mod 2^m and followed once.

Only one representative per class mod 2^m is followed, so this is a search, not a proof.
  python3 states.py 7     (1 s; 11 takes a minute)
"""
import sys
from collections import Counter, deque

import era

P = 1 << 6000


def run(L):
    """one era on affine lists, or None if a needed parity depends on z"""
    n, h, j, k = len(L), [], 0, (L[0][0] + 1, L[0][1])
    while True:
        if k[1] % 2:
            return None
        h.append((k[0] // 2, k[1] // 2))
        if k[0] % 2 == 0:
            break
        j += 1
        assert j < n, "halt"
        k = L[j]
    get = lambda i: L[i] if i < n else (-1, 0)
    add = lambda c, *v: ((sum(a for a, _ in v) + c) % P, sum(b for _, b in v) % P)
    if j == 0:
        return [add(4, get(1), h[0]), add(0, get(2), h[0])] + L[3:]
    return ([add(2, h[0])] + [add(1 + (i == 1), h[i], h[i - 1]) for i in range(1, j)]
            + [add(3 + (j == 1), get(j + 1), h[j], h[j - 1]), add(-1, get(j + 2), h[j])] + L[j + 3:])


def normal(L):
    a, k = next((a, k) for a, k in L if k % 2)
    inv = pow(k, -1, P)
    return [((u - v * a * inv) % P, v * inv % P) for u, v in L]


def main(m):
    # the affine map agrees with era.py
    for R in ([152, 74], [78, 116, 35], [36, 251, 114], [20, 145, 184, 55]):
        assert [a for a, _ in run([(r, 0) for r in R])] == era.nxt_rl(R)
    seen, todo, first = {}, deque(([(4 + D, 8), (2, 4)], 0) for D in (0, 8, 16)), {}
    while todo:
        L, bits = todo.popleft()
        if any(k % 2 for _, k in L):
            L = normal(L)
            key = tuple((a % (1 << m), k % (1 << m)) for a, k in L)
            if key in seen:
                continue
            seen[key] = bits
        N = run(L)
        if N is None:
            todo.extend(([((g + k * e) % P, 2 * k % P) for g, k in L], bits + 1) for e in (0, 1))
            continue
        first.setdefault(len(N), bits)
        if len(N) > 2:
            todo.append((N, bits))
    print("m = %d: %d states, by blocks %s; free bits used when a length first appears: %s" % (
        m, len(seen), dict(sorted(Counter(map(len, seen)).items())), first))


if __name__ == "__main__":
    main(int(sys.argv[1]))
