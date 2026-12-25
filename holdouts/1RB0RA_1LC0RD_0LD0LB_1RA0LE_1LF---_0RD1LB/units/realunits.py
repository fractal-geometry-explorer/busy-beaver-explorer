"""The left-end visits of the real run as rows of units.  A row is the left edge, units 111 (01) 00 or 111 (01) 0000 with gaps, and an
alternating end.  Counts what does not fit, the gaps that break the table of settled neighbours at any distance, and lone walls.
usage: python3 realunits.py snap.txt     (snap.txt: output of snap.c; visits from step 10^6 on)"""
import collections
import sys


def table(a, b):
    """gaps mod 4 between units a, b = (number of zeros at the end, length of the middle)"""
    if b == (2, 0): return (0,) if a[0] == 4 else (2,)
    if b in ((2, 2), (4, 0)): return (2,) if a == (2, 0) else (0, 2)
    return (2,) if a[0] == 4 else (0,)


def row(a):
    """words of snap.c -> units (gap before, kind, middle), last gap"""
    i = gap = 0; u = []
    while i < len(a):
        if a[i][0] not in 'IO': gap = int(a[i]); i += 1; continue
        if a[i] == 'I3':
            mid = 0; j = i + 1
            if j < len(a) and a[j][0] not in 'IO': mid = int(a[j]); j += 1
            if j < len(a) and a[j] in ('O2', 'O4'): u.append((gap, int(a[j][1]), mid)); i = j + 1; gap = 0; continue
        u.append((gap, a[i], 0)); i += 1; gap = 0
    return u, gap


if __name__ == '__main__':
    rows = whole = odd = pairs = near = 0; broken = collections.Counter(); lone = collections.Counter(); ends = collections.Counter()
    for l in open(sys.argv[1]):
        a = l.split()
        if len(a) < 3 or not a[0].isdigit() or int(a[0]) < 10**6: continue
        rows += 1; u, end = row(a[1:]); ends[end] += 1
        odd += any(x[2] % 2 for x in u); alone = [x[1] for x in u if isinstance(x[1], str)]; whole += not alone
        if alone: lone[' '.join(alone)] += 1
        for p, q in zip(u, u[1:]):
            if isinstance(p[1], int) and isinstance(q[1], int):
                pairs += 1; near += q[0] < 26
                if q[0] % 4 not in table(p[1:], q[1:]): broken[p[1:], q[1:], q[0]] += 1
    print('visits', rows, '; rows of whole units only', whole, '; with a middle of odd length', odd)
    print('lone walls in the others (I = ones, O = zeros):', dict(lone))
    print('neighbouring whole units', pairs, ', closer than 26 cells', near, '; gaps against the table', sum(broken.values()), dict(broken))
    print('alternating cells after the last unit:', dict(ends.most_common()))
