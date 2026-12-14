"""Formula-only model of how a level of the lone-top counter fills (thread "Finish the lone-top counter proof").

A level fills at size N' = 2n+1 while the level below runs the steady law at A-size n
(u_1 = 10n+51, u_(i+1) = 16u_i + 27 - 6n). A pass reads the blocks 2X + 6w + 10 (X = 4^N') that the other pass
type pushed: from deficit e it reaches u' = 4e - 3w, and
    u' < 0                  the round ends in this gap,
    0 <= u' <= X - 2N' - 5  overflow, e = u',
    X - 2N' - 5 < u' <= X   DANGER (overflow with I < 2N'+5: Round.v's side condition fails),
    u' > X                  no overflow, the pass ends.
The w-list is the previous pass's entries, plus [-2, -X/4 - 2] for A passes. The first entry is 4y + 10 - 3w_1
(A, odd marker) or 4y - 3w_1 (B, even marker), and the lead landings y follow y' = -3y + D(n, m), D from the
steady law below. Checked against the exact round model on every pass of levels 4 (n = 70) and 6 (n = 286,
rounds 3052..9964). Usage: python3 level_sim.py 34 70 142 286 574  (lower A-sizes n; about 1 min for 574).
Prints, per level, the passes, the longest pass, and the closest approach |u' - X| / X of a pass end to X.
"""
import sys
from fractions import Fraction as F

def ulist(n, m):
    u = [10 * n + 51]
    while len(u) < m: u.append(16 * u[-1] + 27 - 6 * n)
    return u

def Z2(N): return 0 if N == 0 else 12 + sum(2 * 4**j for j in range(2, N + 1))

def level(n):
    N, Np = 2 * n, 2 * n + 1
    X, Xl = 4**Np, 4**n
    U = ulist(n, max(200, n))
    S = sum(2 * 4**k + 4 for k in range(2, n - 1))
    T = lambda J: 4 * n - 7 + 2 * J + 6 + S + 29
    Zl = Z2(n - 1)
    def D(kind, m):
        dy0 = 4**(n + 2) * (U[m] - U[m - 1]); Jp = 4**(n - 1) - 1 - (4 * U[m - 1] + 5)
        yend = 4**n - U[m] + 2 * n - 4; exh = 2 * yend + Zl + 8
        return dy0 - T(Jp) // 2 + exh // 2 + 2 * N - (14 if kind == 'A' else 3)
    # synthetic seed: the closed form of the A lead without its 3^m term
    m = 3; kind = 'A'; P = [0]
    land = int(N + F(240 * Xl - 12, 19) * U[m - 1] + F(Xl * (1747 - 384 * n), 76) - F(144 * n + 967, 152))
    lens, closest, danger = [], None, 0
    while True:
        ws = list(P) + ([-2, -(X // 4) - 2] if kind == 'A' else [])
        e = 4 * land + (10 if kind == 'A' else 0) - 3 * ws[0]
        if not (0 <= e <= X - (2 * Np + 5)): break
        es = [e]
        for w in ws[1:]:
            u = 4 * e - 3 * w
            if X - (2 * Np + 5) < u <= X: danger += 1
            if u < 0 or u > X - (2 * Np + 5): 
                if u > X:
                    d = (u - X) / X
                    closest = d if closest is None else min(closest, d)
                break
            es.append(u); e = u
        lens.append(len(es))
        land = -3 * land + D(kind, m); kind = 'B' if kind == 'A' else 'A'; m += 1; P = es
    return Np, lens, closest, danger

if __name__ == '__main__':
    for n in map(int, sys.argv[1:] or ['34', '70', '142', '286']):
        Np, lens, closest, danger = level(n)
        print('n %d: filling size %d, %d passes, longest %d, DANGER %d, closest pass end |u-X|/X = %.4g'
              % (n, Np, len(lens), max(lens), danger, closest))
