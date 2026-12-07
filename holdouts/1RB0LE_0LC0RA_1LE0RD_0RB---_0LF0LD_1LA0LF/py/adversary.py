"""Worst case of the floor argument (README, "Tenth pass").  Token rules of py/tokz.py, exact integers.

usage: python3 py/adversary.py START ROUNDS PERIOD [EVERY=10]

From round START the run is followed for ROUNDS rounds.  In every PERIOD-th round (counted from START + 1) an
adversary rewrites the round tape before the visit: every digit I between the defect and the top of the exact
layers is turned into O.  The doublers L stay where they are, so every word keeps its height, and the exact layers
(the part of Z that is the binary expansion of 16/15 - c 2^-m, measured on the previous round's clean tape) are
not touched.  On O the defect never stops, so in these rounds it runs onto the exact layers and dies there.
The other rounds run unchanged.

Printed: the round, m (leading doublers), the top of the exact layers F, the bits of the round's fuel need (the
defect dies in its round when need <= 2^m), the margin m - log2(need), and the death height minus 2m.
Stops when a defect survives its round or the digit end is used up.
"""
import sys
from fractions import Fraction as Fr

sys.setrecursionlimit(1000000)
from conveyor import heights, visit, next_round, lead, zstart, exact_height
from fuel import round_need


def floor(W, m, k):
    hs = heights(W)
    c = Fr(288, 127) if k % 2 == 0 else Fr(145, 127)
    if zstart(W) >= len(W): return None
    return exact_height(W, hs, Fr(16, 15) - c / 2 ** m)


def main(R0, R, P, every):
    s, k = list('LLLzLLOLOI'), 6
    while k < R0:
        W, _ = visit(s)
        s, k = next_round(W), k + 1
    F = None
    for j in range(R):
        m, hs, z = lead(s), heights(s), zstart(s)
        hit = F is not None and j % P == 0
        if hit:
            for i in range(m + 1, len(s)):
                if i >= z and hs[i] < F: break
                if s[i] == 'I': s[i] = 'O'
        _, need = round_need(s)
        W, di = visit(s)
        alive = any(t in 'x1z' for t in W)
        hw = heights(W)
        dh = hw[di] - 2 * m if di is not None and di < len(hw) else None
        F = floor(W, m, k)
        if j % every == 0 or alive or F is None:
            print('round %d%s  m %d  exact top F %s  need bits %d  margin %d  death h - 2m %s%s' %
                  (k, ' (adversary)' if hit else '', m, F, need.bit_length(), m - (need.bit_length() - 1), dh,
                   '  DEFECT SURVIVED' if alive else ''), flush=True)
        if alive or F is None:
            if F is None and not alive: print('digit end used up')
            return
        s, k = next_round(W), k + 1


if __name__ == '__main__':
    a = sys.argv
    main(int(a[1]), int(a[2]), int(a[3]), int(a[4]) if len(a) > 4 else 10)
