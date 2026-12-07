#!/usr/bin/env python3
"""Check busycoq/RoundEnd.v `descent_to_restart` against the real run (jump simulation psim.py).

In each round, take the last RecT whose counter is the full lone counter 2^N 1 and whose left side is a trail
S2T (ks0 ++ [kl]) on blank tape (blocks 1^(k+2) 0 11 0) followed by the wall 1^(x+2); predict the next restart's
stack from the theorem, 0^(kl-52) 1^6 S3B(KS N x ++ ks0) 0^6 1^9 0 1^7 (rest), and compare with the simulated one.
usage: roundend_check.py [rounds]      (8 rounds: about a minute; all match, each with N = 1, x = 18)
"""
import sys
from psim import first_restart, run_round
def KS(N, x):
    if N == 0: return []
    if N == 1: return [x + 12]
    return KS(N - 1, 2 * 4**N - 3 * N - 8) + [x + 3 * N + 9]
def Z2(N):
    return 0 if N == 0 else 12 if N == 1 else 2 * 4**N + Z2(N - 1)
def S3B(ks):          # S3B (k :: ks) = S3B ks ++ 0^k 1^6, as runs left to right
    out = []
    for k in ks[::-1]: out += [[0, k], [1, 6]]
    return out
def norm(runs):
    o = []
    for a, b in runs:
        if b == 0: continue
        if o and o[-1][0] == a: o[-1][1] += b
        else: o.append([a, b])
    return o
S = first_restart()
for rnd in range(int(sys.argv[1]) if len(sys.argv) > 1 else 8):
    cands = []
    def hook(S, p):
        word, d0, tp, zi = p
        if tp == 'L' and d0 == 1 and word and all(d == 2 for d in word):
            Lr = [list(t) for t in S.L[:zi]]
            ks0 = []; i = 0
            while i + 4 <= len(Lr) - 1 and Lr[i][0] == 1 and Lr[i+1] == [0, 1] and Lr[i+2] == [1, 2] and Lr[i+3] == [0, 1]:
                ks0.append(Lr[i][1] - 2); i += 4
            if i == len(Lr) - 1 and Lr[i][0] == 1 and ks0:
                cands.append((len(word), Lr[i][1] - 2, ks0[::-1], [list(t) for t in S.R[::-1]]))
    res = run_round(S, on_rect=hook)
    N, x, ksl, Rt = cands[-1]
    z = Rt[0][1] + 1 if Rt and Rt[0][0] == 0 else None     # zeros from the head cell on
    need = Z2(N) + 8
    kl = ksl[-1]
    pred = norm([[0, kl - 52], [1, 6]] + S3B(KS(N, x) + ksl[:-1]) + [[0, 6], [1, 9], [0, 1], [1, 7]]
                + ([[0, z - need]] if z is not None else []) + Rt[1:])
    got = norm([list(t) for t in S.R[::-1]][6:])
    print(f'round {rnd}: {res[0]}, last descent N={N} x={x}, trail blocks {len(ksl)}, enough zeros',
          z is None or z >= need, ', stack predicted by the theorem matches:', pred == got)
