"""Is there a quantity that the list program never changes?  Searches all linear combinations, modulo 2, 3, 5 and 7, of
37 features of a stop (lengths, sums, alternating and weighted sums, counts by remainder mod 4, squares, products).

usage: python3 py/invariants.py        (a few seconds; "0 are conserved" means that there is none)
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from listprog import last, step  # noqa: E402


def features(p):
    stack = list(p[0])
    while stack and stack[-1] == 0:
        stack.pop()
    blocks = [p[1]] + p[2]
    f = []
    for a in (stack, blocks):
        n = len(a)
        f += [n, sum(a), sum(a[::2]), sum(x * (-1) ** i for i, x in enumerate(a[::-1])),
              sum(i * x for i, x in enumerate(a)), sum(i * x for i, x in enumerate(a[::-1])), n * (n - 1) // 2]
        f += [sum(x % 4 == r for x in a) for r in range(4)] + [sum(x % 2 == r for x in a[::2]) for r in range(2)]
        f += [sum(x // 4 for x in a), sum(x * x for x in a)]
    n, m, s, b = len(stack), len(blocks), sum(stack), sum(blocks)
    return f + [n * m, s * b, n * b, s * m, stack[0] if stack else 0, blocks[0], blocks[-1]]


def kernel(rows, p):
    """A basis of the vectors v with r . v = 0 mod p for every row r."""
    n, pivot = len(rows[0]), {}
    for r in rows:
        r = [x % p for x in r]
        for c in range(n):
            if not r[c]:
                continue
            if c not in pivot:
                inv = pow(r[c], -1, p)
                pivot[c] = [x * inv % p for x in r]
                break
            k = r[c]
            r = [(x - k * y) % p for x, y in zip(r, pivot[c])]
    basis = []
    for free in range(n):
        if free in pivot:
            continue
        v = [0] * n
        v[free] = 1
        for c in sorted(pivot, reverse=True):
            v[c] = -sum(pivot[c][j] * v[j] for j in range(c + 1, n)) % p
        basis.append(v)
    return basis


def random_stop(rnd):
    return ([rnd.choice((1, 1, 1, 2, 2, 3, 5)) for _ in range(rnd.randint(1, 10))], rnd.randint(3, 14),
            [rnd.choice((2, 3, 3, 3, 7, 7, 11, 5, 9, 4)) for _ in range(rnd.randint(0, 9))])


def changes(real, rnd, n=1500):
    p, rows = ([1], 3, []), []
    for _ in range(n):
        if not real:
            p = random_stop(rnd)
            if last(p):
                continue
        q = step(*p)
        rows.append([y - x for x, y in zip(features(p), features(q))])
        p = q
    return rows


if __name__ == '__main__':
    rnd = random.Random(1)
    # combinations that have one value on every tape (identities between the features) say nothing
    sample = [features(random_stop(rnd)) for _ in range(300)]
    for real in (True, False):
        rows = changes(real, rnd)
        for p in (2, 3, 5, 7):
            basis = kernel(rows, p)
            good = [v for v in basis if len({sum(a * b for a, b in zip(v, f)) % p for f in sample}) > 1]
            print(f"{'run from blank tape' if real else 'random tapes'}, mod {p}: of the combinations of {len(rows[0])} "
                  f'features, {len(good)} are conserved ({len(basis)} identities)')
