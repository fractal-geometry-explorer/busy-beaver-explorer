"""Synthetic experiments on canonical states: start from (key, big) and run to the next canonical state."""
import sys, pickle, random
from fractions import Fraction
import canon, hacc
from hacc import SMALL

def make(m, k, key, big):
    cank, exact, p, d = key
    c = canon.C(m, k); r = c.run
    r.state = cank[0]; r.dir = -1
    side = r.left; i = 0; right = []
    for e in cank[1:]:
        if e is None: side = right; continue
        cnt = e[1]
        if cnt == -1: cnt = big[i]; i += 1
        side.append([e[0], cnt])
    r.right = [r.right[0]] + list(reversed(right))
    return c

def nxt(m, k, key, big, maxsamples=200000):
    c = make(m, k, key, big)
    r = c.next_state(maxsamples)
    if r is None: return None
    if isinstance(r[0], str): return r
    return r[0], r[1], r[2]

def fit(samples):
    """samples: list of (v, v'); exact affine fit v' = A v + b over Q, or None"""
    n = len(samples[0][0]); mcols = n + 1
    rows = [[Fraction(x) for x in v] + [Fraction(1)] for v, _ in samples]
    out = []
    for j in range(len(samples[0][1])):
        # gaussian elimination on [rows | y]
        M = [r[:] + [Fraction(w[j])] for r, (_, w) in zip(rows, samples)]
        piv = []; rr = 0
        for cidx in range(mcols):
            pr = next((i for i in range(rr, len(M)) if M[i][cidx] != 0), None)
            if pr is None: continue
            M[rr], M[pr] = M[pr], M[rr]
            pv = M[rr][cidx]; M[rr] = [x / pv for x in M[rr]]
            for i in range(len(M)):
                if i != rr and M[i][cidx] != 0:
                    f = M[i][cidx]; M[i] = [x - f * y for x, y in zip(M[i], M[rr])]
            piv.append(cidx); rr += 1
        if any(M[i][-1] != 0 for i in range(rr, len(M))): return None
        if rr < mcols: return "under"
        sol = [Fraction(0)] * mcols
        for i, cidx in enumerate(piv): sol[cidx] = M[i][-1]
        out.append(sol)
    return out
