"""The round map on two-block round starts as a piecewise linear map.  For every [b, c] with b <= N, 3 <= c <= N one
round of atm.py gives the next round start; the starts are grouped by (b mod Mb, c mod Mc) and a class is "linear"
when all its starts give the same number of blocks and every block is one affine function of (b, c) on the whole
class (checked on every start of the class, exact rationals).  Prints the branches for b mod 4 and c mod 16, the
classes that are not linear at c mod 4, 16, 64, and the share of linear classes at each modulus.

usage: roundfit.py <machine> [N]     (default N = 700; about two minutes)"""
import collections
import sys
from fractions import Fraction as F

import atm

CAP = 20000     # moves; a round that does not end by then (the nesting loop of the twin) is left out


def round1(P, B0):
    S = []; frame = False; B = list(B0); mv = 0
    try:
        while True:
            if frame and S[-1][0] >= 4 and len(B) >= 2 and B[0] >= 1 and B[1] >= 1:
                j = S[-1][0] // 2 - 1; S[-1][0] -= 2 * j; B[0] += j; B[1] += 3 * j
                continue
            mv += 1
            if mv > CAP:
                return 'cap'
            _, frame, _ = atm.step(S, frame, B, P)
            if not S and not frame:
                return tuple(B)
    except atm.Degenerate:
        return 'out'


def affine(pts):
    """pts: ((b, c), blocks) with equal lengths -> [(alpha, beta, gamma)] per block if one affine map fits all"""
    base = None
    (b1, c1) = pts[0][0]
    for j in range(1, len(pts)):
        for k in range(j + 1, min(len(pts), j + 40)):
            (b2, c2), (b3, c3) = pts[j][0], pts[k][0]
            det = (b2 - b1) * (c3 - c1) - (b3 - b1) * (c2 - c1)
            if det:
                base = (j, k, det); break
        if base:
            break
    if not base:
        return None
    j, k, det = base; (b2, c2), (b3, c3) = pts[j][0], pts[k][0]; res = []
    for t in range(len(pts[0][1])):
        y1, y2, y3 = pts[0][1][t], pts[j][1][t], pts[k][1][t]
        al = F((y2 - y1) * (c3 - c1) - (y3 - y1) * (c2 - c1), det)
        be = F((b2 - b1) * (y3 - y1) - (b3 - b1) * (y2 - y1), det)
        res.append((al, be, y1 - al * b1 - be * c1))
    for (b, c), out in pts:
        if any(al * b + be * c + ga != out[t] for t, (al, be, ga) in enumerate(res)):
            return None
    return res


def term(co, v):
    return '' if co == 0 else ('%s' % v if co == 1 else '%s·%s' % (co, v))


def show(r):
    out = []
    for al, be, ga in r:
        ts = [x for x in (term(al, 'b'), term(be, 'c'), ('%s' % ga if ga else '')) if x]
        out.append(' + '.join(ts).replace('+ -', '- '))
    return '[' + ', '.join(out) + ']'


def table(M, Mb, Mc, odd=None):
    cls = collections.defaultdict(list)
    for (b, c), v in M.items():
        if (odd is None or b % 2 == odd) and b >= Mb + 8 and c >= Mc + 12:
            cls[(b % Mb, c % Mc)].append(((b, c), v))
    res = {}; un = []; npts = 0
    for k, pts in sorted(cls.items()):
        r = None
        if not any(isinstance(v, str) for _, v in pts) and len(set(len(v) for _, v in pts)) == 1:
            r = affine(pts)
        if r:
            res[k] = r; npts += len(pts)
        else:
            un.append(k)
    return res, un, npts


def main():
    m = sys.argv[1]; P = atm.MACHINES[m]; N = int(sys.argv[2]) if len(sys.argv) > 2 else 700
    M = {(b, c): round1(P, [b, c]) for b in range(1, N + 1) for c in range(3, N + 1)}
    cnt = collections.Counter(v if isinstance(v, str) else '%d blocks' % len(v) for v in M.values())
    print(m, 'starts', len(M), dict(sorted(cnt.items())))
    res, un, n = table(M, 4, 1, odd=0)
    print('even first block, by b mod 4 (starts checked: %d)' % n)
    for k, r in sorted(res.items()):
        print('   b = %d mod 4: %s' % (k[0], show(r)))
    res, un, n = table(M, 4, 16, odd=1)
    print('odd first block, by b mod 4 and c mod 16 (starts checked: %d)' % n)
    for k, r in sorted(res.items(), key=lambda x: (x[0][1], x[0][0])):
        print('   b = %d mod 4, c = %2d mod 16: %s' % (k[0], k[1], show(r)))
    for Mc in (4, 16, 64):
        res, un, n = table(M, 4, Mc, odd=1)
        print('odd first block, c mod %d: %d of %d classes linear (%d starts); not linear: c = %s'
              % (Mc, len(res), len(res) + len(un), n, sorted(set(k[1] for k in un))[:12]))


if __name__ == "__main__":
    main()
