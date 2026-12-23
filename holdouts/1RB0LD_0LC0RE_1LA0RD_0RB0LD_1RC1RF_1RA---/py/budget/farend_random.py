"""Does the candidate potential k + 2f of py/budget/budget.py survive on chains the run does not have?

    python3 py/budget/farend_random.py [SEED] [N] > py/budget/results/farend_random.txt

Random chains that begin like the run's (top run of k digits 1, then rows 0 T 1 or 0 1 T, then up to 25 random rows,
no three blocks in a row): casc + refill + re-read (py/transient/refill.py, the port of lean/Ovf.lean and
lean/Reread.lean) give the next chain; f = 1 when the two rows behind the top run are 0 1. Counts how often
k + 2f drops, by the number of rows between the first two blocks. Computed, not proved.
"""
import os, sys, random, collections
here = os.path.dirname(os.path.abspath(__file__)); tr_dir = os.path.join(here, '..', 'transient')
sys.path.insert(0, tr_dir)
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 5
N = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
sys.argv = [sys.argv[0], '0', '0']; os.environ.setdefault('PREOV', 'unused')
exec(open(os.path.join(tr_dir, 'refill.py')).read().split('res=collections.Counter()')[0])
rng = random.Random(seed); res = collections.Counter(); ex = {}; tot = drop = 0
for _ in range(N):
    k = rng.randint(40, 60)
    w = rng.choice(['0T1', '01T']) + ''.join(rng.choice('1111T0') for _ in range(rng.randint(0, 25)))
    if 'TTT' in w: continue
    r = C.casc([('t1', None) if c == 'T' else ('t0', c == '1') for c in reversed(w)], k)
    if r is None:
        res[('casc has no result', '')] += 1; continue
    rows = C.rows_of(r[1]); pw = ''.join(rr(C.pabsorb(rows, cap(rows)))[0])
    k2 = len(pw) - len(pw.lstrip('1')); w2 = pw[k2:]
    a = w.find('T'); b = w.find('T', a + 1)
    gap = 'no second block' if b < 0 else ('4+' if b - a - 1 >= 4 else str(b - a - 1)) + ' rows to the second block'
    d = (k2 + 2 * int(w2[:2] == '01')) - (k + 2 * int(w[:2] == '01'))
    key = (gap, 'drops' if d < 0 else 'does not drop'); res[key] += 1; ex.setdefault(key, (w, w2, k2 - k))
    tot += 1; drop += d < 0
for key, v in sorted(res.items()):
    print('%6d  %-28s %-14s e.g. %s' % ((v,) + key + (ex.get(key, ''),)))
print('chains: %d; k + 2f drops at %d (%.1f%%)' % (tot, drop, 100.0 * drop / tot))
