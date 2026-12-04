"""Witness lists for tools/lean/TM/Tame.lean (`okW`, `hits_le64`): for the family x_k = c·2^(k+e) - k - d and every
modulus M <= 64, a period P of 2^k mod M from k = 6 on, and for each residue r < M an offset i such that
x_(6+i) = r mod M.  `check B` instead verifies, for every M <= B, that the family meets every residue class mod M
(the classic fact behind `Hits` for all moduli).

usage: python3 tools/py/tame_witnesses.py lean NAME c e d      # prints `def NAME : List (Nat × Nat × List Nat)`
       python3 tools/py/tame_witnesses.py check c e d B"""
import sys


def period(M, K0):
    for P in range(1, M + 2):
        if pow(2, K0 + P, M) == pow(2, K0, M):
            return P


def witnesses(M, c, e, d, K0):
    P = period(M, K0)
    w = {}
    for i in range(M * P):
        k = K0 + i
        w.setdefault((c * 2 ** (k + e) - k - d) % M, i)
        if len(w) == M:
            break
    return P, [w.get(r) for r in range(M)]


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'lean':
        name, c, e, d = sys.argv[2], *map(int, sys.argv[3:6])
        rows = []
        for M in range(1, 65):
            P, w = witnesses(M, c, e, d, 6)
            assert None not in w
            rows.append('(%d, %d, [%s])' % (M, P, ', '.join(map(str, w))))
        print('/-- printed by `python3 tools/py/tame_witnesses.py lean %s %d %d %d` -/' % (name, c, e, d))
        print('def %s : List (Nat × Nat × List Nat) := [\n  %s]' % (name, ',\n  '.join(rows)))
    else:
        c, e, d, B = map(int, sys.argv[2:6])
        bad = [M for M in range(1, B + 1) if None in witnesses(M, c, e, d, max(6, M.bit_length()))[1]]
        print('x = %d*2^(k+%d) - k - %d: moduli up to %d with a residue class never met: %s' % (c, e, d, B, bad or 'none'))
