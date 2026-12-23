"""Standard automatic sequences, as test material and building blocks."""
from math import comb

from .seq import AutSeq


def thue_morse():
    """t[n] = parity of the number of 1s of n in binary: 0 1 1 0 1 0 0 1 ..."""
    return AutSeq.from_morphism({0: (0, 1), 1: (1, 0)}, 0)


def period_doubling():
    """p[n] = (2-adic valuation of n+1) mod 2: 0 1 0 0 0 1 0 1 ..."""
    return AutSeq.from_morphism({0: (0, 1), 1: (0, 0)}, 0)


def rudin_shapiro():
    """r[n] = parity of the number of (possibly overlapping) 11 in the binary expansion of n."""
    return AutSeq.from_morphism({"a": "ab", "b": "ac", "c": "db", "d": "dc"}, "a", {"a": 0, "b": 0, "c": 1, "d": 1})


def paperfolding():
    """The regular paperfolding sequence, f[n] for n >= 0 (f[n] = bit above the lowest 1 of n+1, complemented)."""
    return AutSeq.from_morphism({"a": "ab", "b": "cb", "c": "ad", "d": "cd"}, "a", {"a": 1, "b": 1, "c": 0, "d": 0})


def ruler(cap, k=2):
    """min(cap, k-adic valuation of n+1): the carry length of a base-k counter, capped (the uncapped ruler
    sequence takes infinitely many values, so it is not automatic)."""
    # least significant digit first: count digits k-1 at the low end of n
    delta = []
    for c in range(cap + 1):
        row = []
        for d in range(k):
            if c == cap:
                row.append(cap)
            elif d == k - 1:
                row.append(c + 1)
            else:
                row.append(cap + 1 + c)           # frozen at c
        delta.append(row)
    for c in range(cap):
        delta.append([cap + 1 + c] * k)
    out = list(range(cap + 1)) + list(range(cap))
    return AutSeq.from_lsd(k, delta, out, 0)


def ruler_mod(m, k=2):
    """(k-adic valuation of n+1) mod m."""
    delta = []
    for c in range(m):
        delta.append([m + c] * (k - 1) + [(c + 1) % m])
    for c in range(m):
        delta.append([m + c] * k)
    return AutSeq.from_lsd(k, delta, list(range(m)) * 2, 0)


def pascal(p=2):
    """P[n, j] = binomial(n, j) mod p for a prime p (0 when j > n): a two-dimensional p-automatic sequence, by
    Lucas' theorem (the product of the binomials of the digit pairs)."""
    delta = [[(v * comb(a, b)) % p for a in range(p) for b in range(p)] for v in range(p)]
    return AutSeq(p, delta, list(range(p)), 1, 2).minimized()


def digit_sum_mod(m, k=2):
    """(sum of the base-k digits of n) mod m."""
    return AutSeq(k, [[(s + d) % m for d in range(k)] for s in range(m)], list(range(m)), 0, 1)


NAMED = {
    "thue_morse": thue_morse, "tm": thue_morse, "period_doubling": period_doubling, "pd": period_doubling,
    "rudin_shapiro": rudin_shapiro, "rs": rudin_shapiro, "paperfolding": paperfolding, "pf": paperfolding,
    "pascal": pascal,
}
