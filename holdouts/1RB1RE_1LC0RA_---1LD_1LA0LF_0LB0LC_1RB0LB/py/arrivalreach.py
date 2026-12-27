"""Which real arrivals of 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB have a dangerous piece within reach (27 December 2026).

c/turnex.c finds that a turn halts, in front of short lists of small pieces, only from an ending in state E with
a = 3 mod 4 and with a piece (a', 1), a' not 2 or 4, that is separated from the ending only by passable pieces
(a = 2 mod 4, or (4, 1)).  This reads arrivals.txt (c/arrivals.c: the ending and the last 16 finished pieces of every
arrival) and counts the arrivals with such a piece within reach, by state and a mod 4, and how far behind a stopper the
pieces (a', 1) of the other arrivals in state E with a = 3 mod 4 are.

  python3 py/arrivalreach.py < /tmp/arrivals.txt
"""
import sys, collections


def passable(a, k):
    return a % 4 == 2 or (a, k) == (4, 1)


within, behind, one_stop = collections.Counter(), collections.Counter(), collections.Counter()
for line in sys.stdin:
    f = line.split()
    if not f or f[0] not in ('B', 'E'):
        continue
    st, a = f[0], int(f[1])
    ps = [(int(f[i]), int(f[i + 1])) for i in range(3, 35, 2)]
    reached = False
    for x, k in reversed(ps):
        if k == 1 and x not in (2, 4):
            reached = True
            break
        if not passable(x, k):
            break
    within[(st, a % 4, reached)] += 1
    stops = 0
    for x, k in reversed(ps):
        if k == 1 and x not in (2, 4):
            if stops == 1:
                one_stop[(st, a % 4)] += 1
            break
        if not passable(x, k):
            stops += 1
            if stops > 1:
                break
    if st == 'E' and a % 4 == 3:
        for d, (x, k) in enumerate(reversed(ps), 1):
            if k == 1 and x not in (2, 4):
                behind[(x, d)] += 1
for (st, r, reached), n in sorted(within.items()):
    print(f"state {st}, a = {r} mod 4: {n} arrivals {'WITH' if reached else 'without'} such a piece within reach")
print("pieces (a', 1), a' not 2 or 4, in the last 16 pieces of arrivals in state E with a = 3 mod 4 (piece, place from"
      " the end):", dict(sorted(behind.items())))
print("arrivals with such a piece behind exactly one stopper, by state and a mod 4:", dict(one_stop))
assert not any(n for (st, r, reached), n in within.items() if st == 'E' and r == 3 and reached)
print("OK: no arrival in state E with a = 3 mod 4 has such a piece within reach")
