# Does the machine stay safe when the number of trips of each visit is chosen freely?  (README, "The level is regulated")
# Cell-level truth (model4.py).  Start from visit 60..99 of the real run; at every visit replace the trip count by a
# random number in [TMIN, TMAX] (the same as replacing the front block by another odd size), 300 visits per run.
# usage: adversary.py TMIN TMAX NRUNS
import sys, random
from model4 import *
from visits import pairs, nextvisit
def fmt(c): return ' '.join(f'{a}' if z == 2 else f'{a}_{z}' for a, z in pairs(c[1:]))[:150]
def run(seed, tmin, tmax, start, n):
    rnd = random.Random(seed); cur = [0] + [1] * 11 + [0, 0] + [1] * 3; hist = []
    for v in range(4, start): cur = nextvisit(cur)
    for i in range(n):
        r = post_E(cur)
        if isinstance(r, str): return r, i, hist[-4:]
        k, R = r
        if k % 2 == 0: return 'EVENK', i, hist[-4:]
        t = rnd.randint(tmin, tmax); hist.append((t, fmt(cur)))
        for _ in range(t): R = strip(trip(R))
        cur = [0] + R
tmin, tmax, bad = int(sys.argv[1]), int(sys.argv[2]), 0
for seed in range(int(sys.argv[3])):
    r = run(seed, tmin, tmax, 60 + seed % 40, 300)
    if r:
        bad += 1
        if bad <= 2:
            print(r[0], 'after', r[1], 'visits, seed', seed)
            for h in r[2]: print('   trips', h[0], '| tape', h[1])
print('trips in [%d, %d]: %d of %s runs leave the normal shape (halt or even counter)' % (tmin, tmax, bad, sys.argv[3]))
