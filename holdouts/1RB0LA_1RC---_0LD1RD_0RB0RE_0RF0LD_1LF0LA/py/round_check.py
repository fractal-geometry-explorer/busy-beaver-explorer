#!/usr/bin/env python3
"""Check busycoq/parametric/Round.v against the run.

Round.v proves: if the packet `seg` of a restart is a `Run` derivation from the start state (ks, T, v, n) =
([], 70, 5712, 6) to (ks0 ++ [kl], T, v, n), with every step's side condition, and then v + c = M(n), n >= 1,
kl >= 52, the machine goes from RS(0^6 seg 0^(2c) 0^(Z2 n) 0^8 r) to
RS(0^(kl-52) 1^6 S3B(KS n (T+2c-7n-8) ++ ks0) 0^6 1^9 0 1^7 r)
(round_peak: the same with an empty trail, the first round).
This script builds that derivation from a packet (inc / even / odd / overflow / small overflow + even marker /
tail steps, as Round.Run),
checks every side condition, predicts the next packet and
  - compares it with the jump simulation psim.py for the first `real` rounds,
  - then iterates the prediction alone for `rounds` rounds (each prediction is exact when its conditions hold).
usage: round_check.py [real=8] [rounds=400]     (8 + 400 rounds: about 2 minutes; all conditions hold)
"""
import sys
from collections import Counter
from psim import first_restart, run_round

def M(n): return (2 * 4**(n + 1) - 5) // 3            # the full counter 2^n 1
def Z2(N): return 0 if N == 0 else 12 + 2 * (4**(N + 1) - 16) // 3      # 12 + the sum of 2*4^j, 2 <= j <= N
def KS(N, x):
    out = []
    while N >= 2: out.append(x + 3 * N + 9); x = 2 * 4**N - 3 * N - 8; N -= 1
    if N == 1: out.append(x + 12)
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
TAIL = [[0, 6], [1, 9], [0, 1], [1, 7]]
def cap(v, n): return 3 * v < 2 * (4**(n + 1) - 1)
def NDv(V, n):
    w = V // 4
    if V % 4 == 0 and (3 * w + 4**n == 1 or 6 * w == 4**n + 2): return False
    if V % 4 == 3 and 6 * w == 4**n - 4: return False
    return True
class Fail(Exception): pass
GAPS = None        # a list here collects (n, I, c, blanks left) at every gap (halt_law_check.py)
def req(c, msg):
    if not c: raise Fail(msg)

def derive(W):
    """Run derivation of packet W (runs after the seed); returns the final state, steps and the end gap."""
    st = dict(ks=[], T=70, v=5712, n=6); steps = []
    def inc(k):
        req(cap(st['v'] + k, st['n']), 'inc cap'); st['T'] += 2 * k; st['v'] += k; steps.append('inc')
    def over(c, I):
        n = st['n']; a = n - 2
        req(a >= 0, 'overflow at n < 2'); req(3 * (st['v'] + c) == 2 * 4**(a + 3) - 5, 'overflow max')
        req(2 * a + 9 <= I <= 4**(a + 2), 'overflow I'); req((3 * I - 5 - 4**(a + 2)) % 3 == 0, 'overflow v')
        st['ks'] = [st['T'] + 2 * c - (4 * a + 7)] + st['ks']; st['T'] = 4 * a + 1 + 2 * I
        st['v'] = (3 * I - 5 - 4**(a + 2)) // 3; st['n'] = a + 1; steps.append('overflow')
    def zeros(I, zz):
        while True:
            v, n = st['v'], st['n']; c = M(n) - v
            if GAPS is not None: GAPS.append((n, I, c, zz))
            if I <= c: inc(I); return None
            if zz >= 2 * c + Z2(n) + 8: return (c, zz - (2 * c + Z2(n) + 8))     # the round ends here
            req(n >= 2, 'overflow at n = 1')
            J = min(I - c, 4**n)
            if J < 2 * n + 5: return ('small', c, J)       # OverSmall: needs the even marker next
            over(c, J); I -= c + J; zz -= 2 * (c + J)      # the round-end test below sees only what is left
            if I == 0: return None
    i = 0; carry = 6; odd = False
    while True:
        Z = W[i][1] - carry if i < len(W) else None
        carry = 0
        if Z is not None and W[i:i + 4] == TAIL:
            req(not odd, 'odd marker before the tail')
            req(st['v'] % 4 == 0, 'tail mod 4'); req(cap(st['v'] + 3, st['n']), 'tail cap')
            st['T'] += 29; st['v'] = 64 * (st['v'] + 3) + 16; st['n'] += 3; steps.append('tail')
            i += 4; carry = 6; continue
        zz = Z if Z is not None else 2 * (M(st['n'] + 2) + 8) + Z2(st['n'] + 2) + 20   # blank: long enough
        # (n + 2: also after an odd marker, whose K increments come out of the same blank)
        if odd:
            v, n = st['v'], st['n']; K = min(zz // 2, M(n + 1) - 4 * (v - 2))
            req(n >= 1, 'odd n'); req(cap(v, n), 'odd cap'); req(NDv(v, n), 'odd degenerate')
            req(2 * n + 5 <= K, 'odd K'); req(cap(4 * (v - 2) + K, n + 1), 'odd cap2')
            st['T'] += 11 + 2 * K; st['v'] = 4 * (v - 2) + K; st['n'] = n + 1; steps.append('odd')
            odd = False; zz -= 2 * K
        r = zeros(zz // 2, zz)
        if r and r[0] == 'small':   # Round.R_overe: overflow, 1^6, and K = 2a+2 zeros of the next gap
            _, c, J = r; n = st['n']; a = n - 2; K = 2 * a + 2
            req(zz % 2 == 0 and zz // 2 == c + J, 'small overflow: gap'); req(5 <= J <= 4**(a + 2), 'overflow I (small)')
            req(3 * (st['v'] + c) == 2 * 4**(a + 3) - 5, 'overflow max')
            req(i + 1 < len(W) and W[i + 1] == [1, 6], 'small overflow: even marker next')
            req(i + 2 >= len(W) or (W[i + 2][0] == 0 and W[i + 2][1] >= 2 * K and W[i + 2:i + 6] != TAIL),
                'small overflow: next gap')
            V = 12 * J - 20 + 3 * K - 4**(a + 3); req(V % 3 == 0, 'overflow v')
            req(cap(V // 3, a + 2), 'small overflow cap')
            st['ks'] = [st['T'] + 2 * c - (4 * a + 7)] + st['ks']; st['T'] = 4 * a + 7 + 2 * J + 2 * K
            st['v'] = V // 3; steps.append('overe')
            i += 2; carry = 2 * K; continue
        if r: return st, steps, r[0], r[1], i
        if zz % 2: odd = True; i += 2; carry = 4; continue
        req(cap(st['v'], st['n']), 'even cap'); st['T'] += 6; st['v'] *= 4; st['n'] += 1; steps.append('even')
        i += 2

def predict(W):
    st, steps, c, rest, gi = derive(W)
    ks = st['ks']; n = st['n']; x = st['T'] + 2 * c - (7 * n + 8)
    req(n >= 1, 'end of round: n >= 1')
    if ks:              # Round.round
        req(ks[-1] >= 52, 'end of round: kl >= 52')
        P = [[0, ks[-1] - 52], [1, 6]] + S3B(KS(n, x) + ks[:-1]) + TAIL
    else:               # Round.round_peak (no trail block: the first round)
        req(x + 3 * n >= 43, 'end of round: x + 3n >= 43')
        P = [[0, x + 3 * n - 43], [1, 6]] + S3B(KS(n, x)[:-1]) + TAIL
    if gi < len(W): P += [[0, rest]] + W[gi + 1:]
    return norm(P), steps

real = int(sys.argv[1]) if len(sys.argv) > 1 else 8
rounds = int(sys.argv[2]) if len(sys.argv) > 2 else 400
S = first_restart()
W = norm([list(t) for t in S.R[::-1]])[6:]
tot = Counter()
for k in range(1, rounds + 1):
    try: P, steps = predict(W)
    except Fail as e: print(f'round {k}: side condition fails: {e}'); sys.exit(1)
    tot.update(steps)
    if k <= real:
        res = run_round(S)
        got = norm([list(t) for t in S.R[::-1]])[6:]
        print(f'round {k}: {res[0]}, Run derivation with {len(steps)} steps, next packet predicted by Round.round '
              f'matches the simulation: {P == got}')
        if P != got: sys.exit(1)
    W = P
print(f'{rounds} rounds are Run derivations with every side condition: {dict(tot)}')
