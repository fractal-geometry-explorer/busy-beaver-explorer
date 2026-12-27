"""Every word of L1 (see trip.in_L1) with at most N cells: one trip each.  Counts returns, wrong returns, exits and
halts, and checks that every returning trip leaves a word of L1 again.
usage: python3 closeL1.py MACHINE N"""
import sys
import collections
from trip import Trip, in_L1


def words(N):
    def gen(prefix, L):
        for b in range(2, N - L + 1, 4):
            yield prefix + [1] * b
        for a in range(1, N - L):
            if a % 4 in (1, 2) and L + a + 1 <= N - 2:
                yield from gen(prefix + [1] * a + [0], L + a + 1)
    return gen([], 0)


if __name__ == '__main__':
    m, N = sys.argv[1], int(sys.argv[2])
    tr = Trip(m)
    cnt = collections.Counter()
    bad = []
    for W in words(N):
        r, W2 = tr.run(bytes(W))
        cnt[r] += 1
        if r == 'halt' and len(bad) < 5:
            bad.append(('halt', ''.join(map(str, W))))
        if r == 'ret' and not in_L1(W2):
            cnt['ret-outside-L1'] += 1
            if len(bad) < 5:
                bad.append(('out', ''.join(map(str, W)), ''.join(map(str, W2))))
    print(m, 'N', N, dict(cnt))
    for b in bad:
        print(' ', *b)
