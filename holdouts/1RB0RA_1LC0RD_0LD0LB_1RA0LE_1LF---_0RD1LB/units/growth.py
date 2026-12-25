"""The long regular stretches of the real run.  Input: rows from fastrows STEPS print EVERY.
usage: python3 growth.py rows ROWS N          the last N units of each row, repeats written as (...)^n;  u = 111 (01) 00, v = 111 (01) 0000
       python3 growth.py predict ROWS FROM TO  while a stretch grows: units now + (gap in front of the stretch) / 12 = units at the end?
       python3 growth.py tails ROWS ...        the right ends (last three units), counted, for rightgun.cpp"""
import collections
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from realunits import row


def load(f):
    for l in open(f):
        a = l.split()
        if a and a[0].isdigit() and len(a) > 2: yield int(a[0]), a[1:]


def short(w):
    out = []; i = 0
    while i < len(w):
        best = (0, 0, 0)
        for p in (1, 2, 3, 4):
            r = 1
            while len(w[i:i + p]) == p and w[i + r * p:i + r * p + p] == w[i:i + p]: r += 1
            best = max(best, ((r - 1) * p, -p, r))
        if best[0] >= 2: out.append('(%s)^%d' % (' '.join(w[i:i - best[1]]), best[2])); i -= best[1] * best[2]
        else: out.append(w[i]); i += 1
    return out


def cells(a):
    c = []
    for x in a:
        if x[0] in 'IO': c += [int(x[0] == 'I')] * int(x[1:]); continue
        for _ in range(int(x)): c.append(1 - c[-1] if c else 0)
    return c


if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'rows':
        for n, a in load(sys.argv[2]):
            u, end = row(a); print(n, len(u), ' '.join(short(['%d%s%d' % (g, {2: 'u', 4: 'v'}.get(k, '[%s]' % k), m) for g, k, m in u])[-int(sys.argv[3]):]), '|', end)
    elif mode == 'predict':
        R = [(n, row(a)[0]) for n, a in load(sys.argv[2]) if float(sys.argv[3]) <= n <= float(sys.argv[4])]
        for (n, a), (_, b) in zip(R, R[1:]):       # the last gap that shrinks while the three behind it stay the same
            k = [i for i in range(1, min(len(a), len(b)) - 3) if a[i][0] > b[i][0] and all(a[i + j][0] == b[i + j][0] for j in (1, 2, 3))]
            if k: print(n, 'units', len(a), ', gap in front of unit', k[-1], ':', a[k[-1]][0], ', predicted', len(a) + a[k[-1]][0] // 12)
        print('at the end', R[-1][0], 'units', len(R[-1][1]))
    else:
        tails = collections.Counter()
        for f in sys.argv[2:]:
            for _, a in load(f):
                c = cells(a[-30:]); start = [i for i in range(1, len(c) - 2) if c[i:i + 3] == [1, 1, 1] and not c[i - 1]]
                if len(start) > 2: tails[''.join(map(str, c[start[-3]:]))] += 1
        for t, n in tails.most_common(): print(n, t)
