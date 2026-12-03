"""How the bulk walls of 1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB reset, compared with coin flips.

At a turn the wall's two 0s are deleted and the wall becomes R_K (gap 3K + 1): K = m' + m, where m' is how far (in
steps of three cells) the left segment's new last 0 lies from the turn and m how far the right segment's next 0 lies.
If segment contents behaved like independent fair coins, m and m' would be independent geometric(1/2) on 1, 2, ...,
so P(K) = (K - 1) / 2^K. This script reads the `T` lines of c/trips.c (TA=a TB=b) and prints the observed and the
coin-flip counts, a chi-square, and the walls (turn positions grouped by continuity) with their first resets.

usage: TA=1000000 TB=1020000 ./trips 1020000 0 10000000 | grep '^T ' > turns.txt; python3 wall_resets.py turns.txt
"""
import sys
from collections import Counter


def main(path):
    rows = [l.split() for l in open(path) if l.startswith('T ')]
    c = Counter((int(r[4]) - 1) // 3 for r in rows)
    n = len(rows)
    print(f'{n} turns by the automaton')
    chi = 0.0
    print(' K  observed  coin flips')
    for K in range(1, 14):
        e = n * (K - 1) / 2 ** K
        if e > 0:
            chi += (c[K] - e) ** 2 / e
        print(f'{K:2d} {c[K]:9d} {e:11.1f}')
    tail = sum(v for k, v in c.items() if k >= 14)
    print(f'>=14 {tail:7d} {n * sum((K - 1) / 2 ** K for K in range(14, 300)):11.1f}')
    print(f'chi-square over K = 2..13: {chi:.1f} (11 degrees of freedom)')
    walls = []
    for r in rows:
        k, a, g = int(r[1]), int(r[5]) + int(r[2]), int(r[4])
        for w in walls:
            if abs(w[-1][1] - a) < 300:
                w.append((k, a, g))
                break
        else:
            walls.append([(k, a, g)])
    walls.sort(key=lambda w: w[0][1])
    print(f'{len(walls)} walls, left to right: turns, drift over the window, first resets K')
    for w in walls:
        print(f'  {len(w):5d} turns, drift {w[-1][1] - w[0][1]:7d}, K {[(g - 1) // 3 for _, _, g in w[:15]]}')


if __name__ == '__main__':
    main(sys.argv[1])
