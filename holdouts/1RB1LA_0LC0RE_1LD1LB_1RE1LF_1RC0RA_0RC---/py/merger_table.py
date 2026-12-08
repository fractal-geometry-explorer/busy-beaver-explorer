"""Merger table of the base-4 wall counter 1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC--- (8 December 2026).

Every case is an exact digit-model state (digits.py, every sweep a symbolic run of the machine, runs above 7 are
variables, so a run written as BIG = 10^6 stands for every large run):

    [BIG]w [B]y [0]S1 [r]S3 (nxt) [BIG] C>      (or, with w = 'end', 0^inf [B]y ... : y is the first digit)

The S3 passes a carry to x = [0]S1, which has no run left and merges into y.  The sweeps go on until every wall is
S, S0..S3 again (STD), or the machine halts (HALT).  Walls outside the digit vocabulary are read as single blocks
1^a 0^b (U = 11000 = W23, V = 1110 = W31, ...), so the parser does not stop on them.

usage: python3 merger_table.py table [OUT]     all 15,960 cases (4 processes, a few minutes); summary at the end
       python3 merger_table.py drift STATE.json  K and the drift Delta of every neighbour triple of a saved state
"""
import os, sys, itertools, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import digits as D
from collections import Counter

SP = D.SPEC
SP.shapes.update({'U': [(2, 3)], 'V': [(3, 1)]})
for a in range(1, 8):
    for b in range(1, 24):
        if (a, b) != (1, 2) and not any(v == [(a, b)] for v in SP.shapes.values()):
            SP.shapes['W%d%d' % (a, b)] = [(a, b)]
SP.order = sorted(SP.shapes.items(), key=lambda kv: -len(kv[1]))
STD = {'S', 'S0', 'S1', 'S2', 'S3'}
PH = {'S0': 0, 'S1': 1, 'S2': 2, 'S3': 3}
BIG = 10 ** 6


def fate(st, maxsw=600):
    """Sweep until the merge is over and every wall is standard again; path = the exotic walls seen."""
    merged, path, n0 = False, [], len(st[1])
    for i in range(maxsw):
        ex = [w for w, _ in st[1] if w not in STD]
        if ex: merged = True; path.append('/'.join(ex))
        elif len(st[1]) != n0: merged = True
        elif merged: return 'STD', i, path
        r = SP.sweep(st)
        if r[0] != 'ok': return r[0].upper(), i, path
        st = r[1]
    return 'LIMIT', maxsw, path


def compress(p):
    out = []
    for x in p:
        if out and out[-1][0] == x: out[-1][1] += 1
        else: out.append([x, 1])
    return ' '.join(f'{a}x{b}' if b > 1 else a for a, b in out)


def cases():
    for left in ['end'] + list(PH):
        for y in ('S',) + tuple(PH):
            for B in (0, 1, 2, BIG):
                if left == 'end' and B == BIG: continue
                for r in (0, 1, 2, 3, 4, 5, 6, BIG):
                    for nxt in [None] + [(q, s) for q in PH for s in (0, 1, 2, 3, BIG)]:
                        yield left, y, B, r, nxt


def one(c):
    left, y, B, r, nxt = c
    dig = ([] if left == 'end' else [(left, BIG)]) + [(y, B), ('S1', 0), ('S3', r)] + ([nxt] if nxt else [])
    res, i, p = fate((False, dig, BIG, 'E'))
    return c, res, i, compress(p)[:160]


def life(p, a): return 4 * (a + (p >= 2)) + 2 - p


def drift_rows(digits):
    """(index, y, x, z, K(y,x), Delta(x,z)) for each digit x with both neighbours standard (lean/Drift.lean)."""
    out = []
    for i in range(1, len(digits) - 1):
        (y, ry), (x, rx), (z, rz) = digits[i - 1], digits[i], digits[i + 1]
        if x not in PH or z not in PH: continue
        K = (PH[y] + rx + (PH[x] >= 2)) % 4 if y in PH else None
        out.append((i, y, x, z, K, life(PH[z], rz) - 4 * life(PH[x], rx) + PH[z]))
    return out


if __name__ == '__main__':
    if sys.argv[1] == 'table':
        import multiprocessing as mp
        f = open(sys.argv[2], 'w') if len(sys.argv) > 2 else sys.stdout
        cnt, halty, via_u = Counter(), Counter(), 0
        cs = list(cases())
        with mp.Pool(4) as pool:
            for c, res, i, p in pool.imap(one, cs, chunksize=20):
                left, y, B, r, nxt = c
                g = lambda v: 'N' if v == BIG else str(v)
                nx = '-' if nxt is None else f'{nxt[0]}:{g(nxt[1])}'
                print(res, i, left, y, g(B), g(r), nx, '|', p, file=f, flush=True)
                cnt[res] += 1
                if res == 'HALT':
                    halty[(y, g(r))] += 1; via_u += (' U' in ' ' + p)
        print('SUMMARY', len(cs), 'cases', dict(cnt), '; halts through a U wall:', via_u,
              '; halts by (y, r):', dict(halty), file=f)
    elif sys.argv[1] == 'drift':
        s = json.load(open(sys.argv[2])); dg = [(w, int(r)) for w, r in s['digits']]
        for row in drift_rows(dg): print(*row)
