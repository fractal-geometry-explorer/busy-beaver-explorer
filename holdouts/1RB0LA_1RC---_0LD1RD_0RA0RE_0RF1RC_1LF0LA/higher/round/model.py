#!/usr/bin/env python3
"""Value-level round model of 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA (pure part: lone walkers, no remains)."""
import sys
from collections import Counter
from sp import SP, pack, mk
def M(n): return ((1 << (2 * n + 3)) - 5) // 3          # (2*4^(n+1) - 5)/3
def Z2(N): return 0 if N == 0 else 12 + (2 * 4**(N + 1) - 32) // 3      # = 12 + sum of 2*4^j for j = 2..N
def KS(N, x):
    out = []
    # 2*4^N - 3N - 8 goes in compact form (sp.py): the n gaps of a staircase never exist as plain numbers
    while N >= 2: out.append(pack(x + 3 * N + 9)); x = mk(1, 2 * N + 1, -3 * N - 8); N -= 1
    if N == 1: out.append(pack(x + 12))
    return out[::-1]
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
            if zz >= 2 * c + Z2(n) + 9: return (c, zz - (2 * c + Z2(n) + 9))
            req(n >= 2, 'overflow at n = 1')
            J = min(I - c, 4**n)
            if J < 2 * n + 5: return ('small', c, J)
            over(c, J); I -= c + J; zz -= 2 * (c + J)
            if I == 0: return None
    i = 0; carry = 1; odd = False
    while True:
        Z = W[i][1] - carry if i < len(W) else None
        if Z is not None: req(W[i][0] == 0 and Z >= 0, 'gap expected')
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
    full = KS(n, x) + ks
    req(full[-1] >= 46, 'end: kl')
    log('death', n, rest if gi < len(W) else None)
    P = [[0, full[-1] - 24], [1, 6]] + S3B(full[:-1]) + E
    if gi < len(W):
        new = norm(P + [[0, pack(rest)]] + W[gi + 1:gi + 3])
        del B[max(0, len(B) - (gi + 3)):]
    else:
        new = norm(P); del B[:]
    B.extend(reversed(new))
    return steps, st
