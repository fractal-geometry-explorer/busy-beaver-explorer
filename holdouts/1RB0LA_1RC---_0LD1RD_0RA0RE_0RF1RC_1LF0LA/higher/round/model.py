#!/usr/bin/env python3
"""Value-level round model of 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA (pure part: lone walkers, no remains)."""
import sys
from collections import Counter
from itertools import chain
from sp import SP, pack, mk, terms, sum_shifted, run
def M(n): return ((1 << (2 * n + 3)) - 5) // 3          # (2*4^(n+1) - 5)/3
def Z2(N): return 0 if N == 0 else 12 + (2 * 4**(N + 1) - 32) // 3      # = 12 + sum of 2*4^j for j = 2..N
def KSdown(N, x):
    """the gaps of KS from the nearest one outwards, one at a time: a full staircase has tens of millions"""
    # 2*4^N - 3N - 8 goes in compact form (sp.py): the n gaps of a staircase never exist as plain numbers
    while N >= 2: yield pack(x + 3 * N + 9); x = mk(1, 2 * N + 1, -3 * N - 8); N -= 1
    if N == 1: yield pack(x + 12)
def KS(N, x): return list(KSdown(N, x))[::-1]
def S3B(ks):
    out = []
    for k in reversed(ks): out += [[0, k], [1, 6]]
    return out
def norm(runs):
    o = []
    for a, b in runs:
        if b == 0: continue
        if o and o[-1][0] == a: o[-1][1] += b
        else: o.append([a, b])
    return o
def norm_shared(runs):
    """norm of a stream of runs, as shared runs (sp.run)"""
    o = []; pa = None; pb = 0
    for a, b in runs:
        if b == 0: continue
        if a == pa: pb += b
        else:
            if pa is not None: o.append(run(pa, pb))
            pa, pb = a, b
    if pa is not None: o.append(run(pa, pb))
    return o
E = [[0, 6], [1, 12], [0, 2], [1, 4]]
SEED = [[0, 3], [1, 6]] + E
def cap(v, n):
    b = v.bit_length()          # quick answers from the size: v < 2^(2n+1) is inside, v >= 4^(n+1) is outside
    if n >= 1 and b <= 2 * n + 1: return True
    if b >= 2 * n + 3: return False
    return 3 * v < 2 * (4**(n + 1) - 1)
def NDv(V, n):
    w = V // 4
    if V % 4 == 0 and (3 * w + 4**n == 1 or 6 * w == 4**n + 2): return False
    if V % 4 == 3 and 6 * w == 4**n - 4: return False
    return True
class Fail(Exception): pass
class Arrive(Fail):
    def __init__(s, st, steps, i, zz): s.st, s.steps, s.i, s.zz = st, steps, i, zz; Fail.__init__(s, 'arrive at remains')
def req(c, msg):
    if not c: raise Fail(msg)
LOG = None
def log(*a):
    if LOG is not None: LOG.append(a)

BIG = 1 << 64; MINB = 32; MAXB = 1 << 20; NOBATCH = False
def leM(u, N):                      # u <= M(N), from the size where possible
    if u < 0: return True
    b = u.bit_length()
    return b <= 2 * N + 1 or (b <= 2 * N + 2 and 3 * u <= (1 << (2 * N + 3)) - 5)
def batchable(Z, v, n):
    """cheap test before batch(): a large even gap whose own step is a plain one"""
    if NOBATCH or n < 1 or not (isinstance(Z, SP) or Z >= BIG) or Z % 2: return False
    u = v + Z // 2
    return geL(u, n) and leM(u, n)
def geL(u, n): return u >= 0 or (-u).bit_length() <= 2 * n + 2      # u > -4^(n+1): what cap() asks of a negative value
def batch(W, i, v, n):
    """A run of plain steps of a climb, done at once. From gap index i, as long as the tape shows  0^g 1^6  with g even
    and large, a step is: u = v + g/2, required -4^(n+1) < u <= M(n); then v = 4u, T += g + 6, n += 1. With
    u' = 4u + g'/2 and g'/2 >= 8: u' <= M(n+1) = 4 M(n) + 5 gives u <= M(n), so the upper bound at the last step of a
    run implies it at every step before; and u/4^n never decreases, so the lower bound at the first step implies it
    at every later one. Only the first and the last u are computed (the last as one sum of shifted terms). Returns (m, new v, increase of T), or the gap index up to which no
    batch is possible."""
    L = len(W); gaps = []; j = i
    while j + 1 < L and len(gaps) < MAXB:      # a longer run is taken in pieces: the terms of all its gaps take gigabytes
        a = W[j]; g = a[1]
        if a[0] != 0 or not (isinstance(g, SP) or g >= BIG) or g % 2 or W[j + 1] != [1, 6]: break
        gaps.append(g); j += 2
    if n < 1 or len(gaps) < MINB or not geL(v + gaps[0] // 2, n): return j
    hs = [g // 2 for g in gaps]
    def ulast(m):
        pairs = [(2 * (m - 1), v)]
        for k in range(m): terms(hs[k], 2 * (m - 1 - k), pairs)
        return sum_shifted(pairs)
    ok = leM
    m = len(gaps); u = ulast(m)
    if not ok(u, n + m - 1):        # the longest prefix that passes (the condition is monotone)
        lo, hi = 0, m
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if ok(ulast(mid), n + mid - 1): lo = mid
            else: hi = mid
        m = lo
        if m < MINB: return j
        u = ulast(m)
    pairs = []
    for k in range(m): terms(gaps[k], 0, pairs)
    return m, 4 * u, sum_shifted(pairs) + 6 * m
def derive(W):
    """W = runs after the seed. Returns final state, steps, c, rest, index of the gap where the walker dies."""
    st = dict(ks=[], T=64, v=2111, n=5); steps = []
    def inc(k):
        req(cap(st['v'] + k, st['n']), 'inc cap'); st['T'] += 2 * k; st['v'] += k; steps.append('inc'); st['since'] = st.get('since', 0) + k
    def over(c, I):
        n = st['n']; a = n - 2
        req(a >= 0, 'overflow at n < 2'); req(3 * (st['v'] + c) == 2 * 4**(a + 3) - 5, 'overflow max')
        req(2 * a + 9 <= I <= 4**(a + 2), 'overflow I'); req((3 * I - 5 - 4**(a + 2)) % 3 == 0, 'overflow v')
        log('over', n, I, I - (2 * a + 9))
        st['ks'] = [pack(st['T'] + 2 * c - (4 * a + 7))] + st['ks']; st['T'] = 4 * a + 1 + 2 * I
        st['v'] = (3 * I - 5 - 4**(a + 2)) // 3; st['n'] = a + 1; steps.append('overflow'); st['since'] = 0
    def zeros(I, zz):
        while True:
            v, n = st['v'], st['n']
            if n >= 1:              # I <= M(n) - v decided from the size alone where possible: M(n) >= 2^(2n+1)
                nv = v + I
                if nv < 0 or nv.bit_length() <= 2 * n + 1: inc(I); return None
            c = M(n) - v
            if I <= c: inc(I); return None
            if LOG is not None: LOG.append(('near', n, zz - (2 * c + Z2(n) + 4)))      # 0 would be a halt (busycoq/round/Halt.v)
            if zz >= 2 * c + Z2(n) + 9: return (c, zz - (2 * c + Z2(n) + 9))
            req(n >= 2, 'overflow at n = 1')
            J = min(I - c, 4**n)
            if J < 2 * n + 5: return ('small', c, J)
            over(c, J); I -= c + J; zz -= 2 * (c + J)
            if I == 0: return None
    i = 0; carry = 1; odd = False; nob = 0
    while True:
        Z = W[i][1] - carry if i < len(W) else None
        if Z is not None: req(W[i][0] == 0 and Z >= 0, 'gap expected')
        if Z is not None and carry == 0 and not odd and i >= nob and batchable(Z, st['v'], st['n']):
            b = batch(W, i, st['v'], st['n'])
            if isinstance(b, tuple):
                st['T'] += b[2]; st['v'] = b[1]; st['n'] += b[0]; steps.extend(['inc', 'even'] * b[0]); st['since'] = 0
                i += 2 * b[0]; continue
            nob = i + 2 * MINB          # a short run or a short passing prefix: step by step for a while
        if Z is not None and carry == 0 and W[i:i + 4] == E:
            req(not odd, 'odd marker before E'); req(st['v'] % 4 == 0, 'E mod 4'); req(cap(st['v'] + 3, st['n']), 'E cap')
            req(i + 4 >= len(W) or (W[i + 4][0] == 0 and W[i + 4][1] >= 5), 'E: 5 zeros behind')
            log('E', st['n'], W[i + 4][1] if i + 4 < len(W) else None)
            st['T'] += 25; st['v'] = 64 * st['v'] + 191; st['n'] += 3; steps.append('E'); st['since'] = 0
            i += 4; carry = 1; continue
        carry = 0
        zz = Z if Z is not None else 2 * (M(st['n'] + 2) + 8) + Z2(st['n'] + 2) + 20
        if odd:
            v, n = st['v'], st['n']; K = min(zz // 2, M(n + 1) - 4 * (v - 2))
            req(n >= 1, 'odd n'); req(cap(v, n), 'odd cap'); req(NDv(v, n), 'odd degenerate')
            req(2 * n + 5 <= K, 'odd K'); req(cap(4 * (v - 2) + K, n + 1), 'odd cap2')
            log('odd', n, K - (2 * n + 5))
            st['T'] += 11 + 2 * K; st['v'] = 4 * (v - 2) + K; st['n'] = n + 1; steps.append('odd'); st['since'] = 0
            odd = False; zz -= 2 * K
        r = zeros(zz // 2, zz)
        if r and r[0] == 'small':
            _, c, J = r; n = st['n']; a = n - 2; K = 2 * a + 2
            req(zz % 2 == 0 and zz // 2 == c + J, 'small overflow: gap'); req(5 <= J <= 4**(a + 2), 'overflow I (small)')
            req(3 * (st['v'] + c) == 2 * 4**(a + 3) - 5, 'overflow max')
            req(i + 1 < len(W) and W[i + 1] == [1, 6], 'small overflow: even marker next')
            req(i + 2 >= len(W) or (W[i + 2][0] == 0 and W[i + 2][1] >= 2 * K and W[i + 2:i + 6] != E),
                'small overflow: next gap')
            V = 12 * J - 20 + 3 * K - 4**(a + 3); req(V % 3 == 0, 'overflow v'); req(cap(V // 3, a + 2), 'small overflow cap')
            log('overe', n, J)
            st['ks'] = [pack(st['T'] + 2 * c - (4 * a + 7))] + st['ks']; st['T'] = 4 * a + 7 + 2 * J + 2 * K
            st['v'] = V // 3; steps.append('overe'); st['since'] = 0
            i += 2; carry = 2 * K; continue
        if r: return st, steps, r[0], r[1], i
        if i + 1 < len(W) and W[i + 1] != [1, 6]: raise Arrive(st, steps, i, zz)
        if not (i + 1 < len(W) and W[i + 1] == [1, 6]): req(False, 'mark expected: %r' % (W[i + 1:i + 3],))      # message built only on failure
        if zz % 2: odd = True; i += 2; carry = 4; continue
        req(cap(st['v'], st['n']), 'even cap'); st['T'] += 6; st['v'] *= 4; st['n'] += 1; steps.append('even'); st['since'] = 0
        i += 2

def cycle(r):
    """r = right side at a restart L0 C> r (first run = gap). Returns the next restart's right side."""
    req(r == [] or (r[0][0] == 0 and r[0][1] >= 26), 'restart: first gap >= 26')
    # r is a normalised run list (every restart tape is), so W is too: no pass over the whole tape
    W = ([[0, r[0][1] - 21]] + r[1:]) if r else []
    st, steps, c, rest, gi = derive(W)
    ks = st['ks']; n = st['n']; x = st['T'] + 2 * c - (7 * n + 8)
    req(n >= 1, 'end: n >= 1')
    full = KS(n, x) + ks
    req(full[-1] >= 46, 'end: kl')
    log('death', n, rest if gi < len(W) else None)
    P = [[0, full[-1] - 24], [1, 6]] + S3B(full[:-1]) + E
    if gi < len(W): return norm(P + [[0, pack(rest)]] + W[gi + 1:gi + 3]) + W[gi + 3:], steps, st      # the far part is untouched
    return norm(P), steps, st

class Near:
    """a tape stored far end first (a stack whose top is the restart's first gap), read as near-to-far runs"""
    def __init__(s, B, first): s.B = B; s.n = len(B); s.first = first
    def __len__(s): return s.n
    def __getitem__(s, i):
        if isinstance(i, slice): return [s[j] for j in range(*i.indices(s.n))]
        return s.first if i == 0 else s.B[s.n - 1 - i]
def cycle_rev(B):
    """cycle() on a tape stored far end first, changed in place: a cycle touches only the near end, so its cost does
    not grow with the length of the tape. Returns (steps, st); raises like cycle() before changing anything."""
    req(B == [] or (B[-1][0] == 0 and B[-1][1] >= 26), 'restart: first gap >= 26')
    W = Near(B, [0, B[-1][1] - 21]) if B else []
    st, steps, c, rest, gi = derive(W)
    ks = st['ks']; n = st['n']; x = st['T'] + 2 * c - (7 * n + 8)
    req(n >= 1, 'end: n >= 1')
    down = chain(reversed(ks), KSdown(n, x)); first = next(down)       # the new gaps, nearest first
    req(first >= 46, 'end: kl')
    log('death', n, rest if gi < len(W) else None)
    # the new near end, as shared runs from the start: a full staircase has tens of millions of gaps, and a plain
    # list for each of them (as S3B and norm make) would take gigabytes for a moment
    P = [[(0, first - 24), (1, 6)], ((s, v) for k in down for s, v in ((0, k), (1, 6))), E]
    if gi < len(W):
        P += [[(0, pack(rest))], W[gi + 1:gi + 3]]
        new = norm_shared(x for part in P for x in part)
        del B[max(0, len(B) - (gi + 3)):]
    else:
        new = norm_shared(x for part in P for x in part); del B[:]
    new.reverse(); B.extend(new)
    return steps, st
