"""Python mirror of the Lean checker in lean/Jump.lean and lean/Bound.lean (`move`): the largest whole cycle F k of
leading walls in state 4 that fits, else a move Pj (a sweep that bounces at the first wall not in state 3, then the
whole cycle of the walls below it) that fits, each with exact gap changes and the least gaps it needs, else one exact
sweep of hybrid.sweep.  It checks each round
(overflow) against the log of accel.py when one is given, and prints the number of checker moves and the lower bound
on sweeps that lean/Bound.lean uses.

usage: python3 jumpcheck.py ROUNDS [ACCEL_LOG]     (1,008 rounds: about 15 s)"""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hybrid as hyb
SI = {'1001': 0, '1001100': 1, '100110': 2, '10011': 3, '10010': 4, '0': 5}
SW = {v: k for k, v in SI.items()}
NXT = {0: 1, 1: 2, 2: 3, 4: 0, 5: 0}

def oneJ(j, s):
    """lean oneJ (j-1) s: one sweep bouncing at wall j (walls 1..j-1 in state 3): (states, d, r, n)."""
    d = [0] * (j + 1); r = [0] * (j + 1); d[0] = 1; r[0] = 1
    if s == 0: d[j] = -1; r[j] = 1
    elif s == 4: d[j - 1] += 1; d[j] -= 1; r[j] = 1
    elif s == 5:
        d[j - 1] -= 1; r[j] = 1
        if j == 1: r[0] = 2
        else: r[j - 1] = 1
    return ([4] * (j - 1) + [NXT[s]], d, r, 1)

def comp(a, b):
    Sa, da, ra, na = a; Sb, db, rb, nb = b
    return (Sb, [x + y for x, y in zip(da, db)], [max(x, y - z) for x, y, z in zip(ra, rb, da)], na + nb)

def lift(J, s):
    S, d, r, n = J; return (S + [s], d + [0], r + [0], n)

def table(K):
    """lean tab K: F m for m < K and Pj at wall m + 1."""
    T = {}; FT = []; f = ([], [0], [0], 0)
    for k in range(1, K + 1):
        FT.append(f)
        for s in (0, 1, 2, 4, 5): T[(k, s)] = comp(oneJ(k, s), lift(f, NXT[s]))
        P = lambda s: T[(k, s)]
        f = comp(lift(f, 4), comp(P(4), comp(P(0), comp(P(1), P(2)))))
    return T, FT

def fits(v, r): return len(v) == len(r) and all(x >= y for x, y in zip(v, r))

def cycstep(FT, g0, toks):
    m = 0
    while m < len(toks) and toks[m][0] == '10010': m += 1
    for k in range(m, 0, -1):
        if k >= len(FT): continue
        S, d, r, n = FT[k]
        v = [g0] + [t[1] for t in toks[:k]]
        if fits(v, r):
            v = [x + y for x, y in zip(v, d)]
            return v[0], [[SW[S[i]], v[i + 1]] for i in range(k)] + toks[k:], n
    return None

def jstep(T, g0, toks):
    j = 0
    while j < len(toks) and toks[j][0] == '10011': j += 1
    if j >= len(toks) or toks[j][0] not in SI: return None
    J = T.get((j + 1, SI[toks[j][0]]))
    if J is None: return None
    S, d, r, n = J
    v = [g0] + [t[1] for t in toks[:j + 1]]
    if not fits(v, r): return None
    v = [x + y for x, y in zip(v, d)]
    return v[0], [[SW[S[i]], v[i + 1]] for i in range(j + 1)] + toks[j + 1:], n

if __name__ == '__main__':
    maxr = int(sys.argv[1]); ref = None
    if len(sys.argv) > 2:
        ref = [l.split(' walls ')[1].split(' ', 1)[1] for l in open(sys.argv[2]).read().split('\n') if l.startswith('round ')]
    T, FT = table(180)
    g0, toks = hyb.norm('1000' * 22 + '10010' + '1000' * 9 + '1001')
    N = 5477; it = 0; rounds = 0; t0 = time.time()
    while rounds < maxr:
        it += 1
        r = cycstep(FT, g0, toks) or jstep(T, g0, toks)
        if r:
            g0, toks, n = r; N += n; continue
        r = hyb.sweep(g0, toks)
        if isinstance(r, str): print('STOP', r); break
        g0, toks = r; N += 1
        if g0 == 0 and toks[0][0] == '1001':
            rounds += 1
            if ref is not None:
                w = ' '.join('%s:%d' % (t[0], t[1]) for t in toks)
                if w != ref[rounds - 1]: print('MISMATCH at round', rounds); break
    print('rounds', rounds, 'checker moves', it, 'steps at least', N, '(%.3e)' % N, 'walls', len(toks), 't=%.0fs' % (time.time() - t0))
