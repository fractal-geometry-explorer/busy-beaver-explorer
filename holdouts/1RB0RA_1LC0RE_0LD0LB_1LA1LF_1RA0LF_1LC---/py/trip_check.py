"""Checks a way written by c/trips.cpp: python3 trip_check.py P Q FILE
Each line is a tape at the start of a trip.  A run with c runs to its right is "long" from T(c) cells (T(c) = P*c + Q,
rounded up to a multiple of 4, at least 8); of a long run the line keeps only the remainder mod 4.  For each line some
choice of lengths for the long runs is run on the plain simulator runs.py and must give the next line, or, for the last
line, the halt."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import runs

P, Q = float(sys.argv[1]), int(sys.argv[2])
T = lambda c: max(8, (int(P * c) + Q + 3) // 4 * 4)
canon = lambda r: [n if n < T(len(r) - 1 - i) else T(len(r) - 1 - i) + (n - T(len(r) - 1 - i)) % 4 for i, n in enumerate(r)]

def trip(r):
    s = runs.start(r)
    for _ in range(10**6):
        if not s.step(): return None
        if s.st == 0 and not s.L and s.h == 0: return runs.canon(s.runs())
    raise SystemExit('trip too long')

way = [list(map(int, l.split())) for l in open(sys.argv[3])]
assert way[0] == [6], 'the way must start from the runs of the first trip from blank tape'
for k, r in enumerate(way):
    want = canon(way[k + 1]) if k + 1 < len(way) else None
    long = [i for i, n in enumerate(r) if n >= T(len(r) - 1 - i)]
    for low in [None] + long:
        x = [n + (100 if i in long and i != low else 0) for i, n in enumerate(r)]
        y = trip(x)
        if (canon(y) if y else None) == want: break
    else: raise SystemExit('line %d: no choice gives the next line' % (k + 1))
print('%d trips checked; the last one halts, from' % len(way), *x)
