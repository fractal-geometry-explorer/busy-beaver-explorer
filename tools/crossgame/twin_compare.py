#!/usr/bin/env python3
"""twin_compare.py merge F G : do two twinrun outputs ever have the same tape behind the lattice (state, lattice length mod 23,
                               cells and ones behind it all equal; necessary for equality)?  From step 10^7 on.
twin_compare.py depth F G [FROM] : best shift between two edgedepth outputs: visits that agree with depths cut at 200, and exactly.
twin_compare.py tape FILE K A B  : write the start tape of twinrun's k a b."""
import sys


def merge(f, g):
    def load(p):
        r = {}
        for line in open(p):
            w = line.split()
            if float(w[0]) >= 1e7:
                r.setdefault((w[1], int(w[2]) % 23, int(w[3]), int(w[4])), (w[0], w[2]))
        return r
    a, b = load(f), load(g)
    both = [k for k in a if k in b]
    print(len(a), 'and', len(b), 'different tapes behind the lattice; possible coincidences:', len(both))
    for k in both[:10]:
        print('  ', k, a[k], b[k])


def depth(f, g, start=20):
    x, y = ([int(line.split()[0]) for line in open(p)] for p in (f, g))
    best = None
    for off in range(-1000, 1001):
        idx = [i for i in range(start, len(x)) if 0 <= i + off < len(y)]
        if len(idx) > 800:
            r = (sum(min(x[i], 200) == min(y[i + off], 200) for i in idx) / len(idx), sum(x[i] == y[i + off] for i in idx), len(idx), off)
            best = max(best, r) if best else r
    print('shift %d: %d visits compared, %.1f%% agree with depths cut at 200, %d exactly' % (best[3], best[2], 100 * best[0], best[1]))


if __name__ == '__main__':
    if sys.argv[1] == 'merge':
        merge(*sys.argv[2:4])
    elif sys.argv[1] == 'depth':
        depth(sys.argv[2], sys.argv[3], *map(int, sys.argv[4:5]))
    else:
        k, a, b = map(int, sys.argv[3:6])
        open(sys.argv[2], 'w').write('10111011010111011101100' * k + '1011' + '1011101100' * a + '1011101110110010110' + '1011' * b + '10\n')
