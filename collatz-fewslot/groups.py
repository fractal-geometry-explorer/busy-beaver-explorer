"""Permutation helpers for judging what a set of realized blocks can compute.

Permutations are tuples g with slot i -> g[i]. Products are in execution order: mul(p, q) = first p, then q.

Controlled instructions. Two blocks with the same (k, s) can be packed under one input bit (the chunk layout does
not depend on the bit). If the bit chooses sigma0 or sigma1, and the source program wants alpha or beta at that
point, the compiler keeps a frame pi (logical label L sits in physical slot pi[L]). It needs
    sigma0 o pi o alpha^{-1} = sigma1 o pi o beta^{-1}     (maps composed right to left),
i.e. the *difference* sigma1^{-1} sigma0 must equal pi (beta^{-1} alpha) pi^{-1}; the frame then becomes
sigma0 pi alpha^{-1}, which does not depend on the input. So what matters at a given (k, s) is the set of
differences D = {sigma1^{-1} sigma0}; if D contains a whole conjugacy class, every source instruction whose
difference lies in that class can be compiled at cost k whatever the frame.

For Barrington's theorem on 5 slots the differences that occur are 5-cycles (one conjugacy class of 24 in S5).
"""

from __future__ import annotations

from collections import deque
from itertools import permutations
from typing import Iterable


def mul(p, q):
    return tuple(q[p[i]] for i in range(len(p)))


def inv(p):
    r = [0] * len(p)
    for i, j in enumerate(p):
        r[j] = i
    return tuple(r)


def ident(n):
    return tuple(range(n))


def cycle_type(p) -> tuple[int, ...]:
    n = len(p)
    seen = [False] * n
    out = []
    for i in range(n):
        if not seen[i]:
            L = 0
            j = i
            while not seen[j]:
                seen[j] = True
                j = p[j]
                L += 1
            out.append(L)
    return tuple(sorted(out, reverse=True))


def closure(gens: Iterable, n: int, limit: int = 50000) -> set:
    gens = [tuple(g) for g in gens]
    e = ident(n)
    seen = {e}
    dq = deque([e])
    while dq:
        x = dq.popleft()
        for g in gens:
            y = mul(x, g)
            if y not in seen:
                seen.add(y)
                if len(seen) > limit:
                    return seen
                dq.append(y)
    return seen


def group_order(gens: Iterable, n: int) -> int:
    gens = [tuple(g) for g in gens]
    if n <= 8:
        return len(closure(gens, n, limit=10 ** 6))
    from sympy.combinatorics import Permutation, PermutationGroup  # optional, n > 8 only

    return int(PermutationGroup([Permutation(list(g)) for g in gens]).order())


def is_symmetric(gens: Iterable, n: int) -> bool:
    import math

    return group_order(gens, n) == math.factorial(n)


def differences(S: Iterable) -> set:
    """All sigma1^{-1} o sigma0 (as maps, right to left) for sigma0, sigma1 in S, in mul() convention."""
    S = [tuple(s) for s in S]
    out = set()
    for s0 in S:
        for s1 in S:
            # map composition sigma1^{-1} o sigma0 = first sigma0 then sigma1^{-1}
            out.add(mul(s0, inv(s1)))
    return out


def conj_class(p) -> set:
    n = len(p)
    ct = cycle_type(p)
    return {q for q in permutations(range(n)) if cycle_type(q) == ct}


def class_coverage(D: Iterable, n: int) -> dict:
    """For each cycle type: (how many elements of D have it, size of the class)."""
    from math import factorial, prod
    from collections import Counter

    cnt = Counter(cycle_type(d) for d in D)
    out = {}
    for ct, c in sorted(cnt.items()):
        # class size n! / prod(m_i! * i^{m_i})
        mult = Counter(ct)
        size = factorial(n) // prod(factorial(m) * (L ** m) for L, m in mult.items())
        out[ct] = (c, size)
    return out
