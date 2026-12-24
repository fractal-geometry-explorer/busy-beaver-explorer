#!/usr/bin/env python3
"""Fold the run-length snapshots of c/snap.c into strata.

    /tmp/snap 9000000000 62532 65039 67612 | python3 py/strata.py 420

<s^k> is k runs of length 6; <A...^k> and <B...^k> are k copies of a rotation of (2 6 10) or (2 10 6),
named by the first digits of the three runs. The argument is how many characters of the right end to show.
"""
import sys

MOTIFS = [('A', ['2', '6', '10']), ('A', ['6', '10', '2']), ('A', ['10', '2', '6']),
          ('B', ['2', '10', '6']), ('B', ['10', '6', '2']), ('B', ['6', '2', '10']), ('s', ['6'])]


def fold(r):
    j = len(r)
    while j > 0 and r[j - 1] == '1':
        j -= 1
    tail, r = len(r) - j, r[:j]
    out, i = [], 0
    while i < len(r):
        best = None
        for name, m in MOTIFS:
            k = 0
            while r[i + k * len(m):i + (k + 1) * len(m)] == m:
                k += 1
            if k * len(m) >= (6 if len(m) == 3 else 2) and (best is None or k * len(m) > best[2]):
                best = (name + ''.join(x[0] for x in m) if len(m) == 3 else 's', k, k * len(m))
        if best:
            out.append(f'<{best[0]}^{best[1]}>')
            i += best[2]
        else:
            out.append(r[i])
            i += 1
    return ' '.join(out) + f' |tail {tail}'


width = int(sys.argv[1]) if len(sys.argv) > 1 else 400
for line in sys.stdin:
    f = line.split()
    print(f[0], fold(f[2:])[-width:])
