# analyze.py DIR: per class and per lemma, pump halting rates
import json, glob, os, sys, collections
D = sys.argv[1]
M = json.load(open('machines.json'))
R = {}
for f in glob.glob(D + '/*.json'):
    t = open(f).read().strip()
    if t: R[os.path.basename(f)[:-5]] = json.loads(t)
def rates(r):
    if 'error' in r: return None
    F = r['fam']; out = {}
    for k, v in F.items(): out[k] = (v['halt'], v['n'])
    return out
def late(r):  # halts that took >= 1e5 steps
    return sum(1 for h in r.get('halts', []) if h[5] >= 100000 and h[1] != 0)
cls = collections.defaultdict(lambda: collections.Counter())
rows = []
for t, title, m in M:
    r = R.get(m)
    if r is None: continue
    if 'error' in r: rows.append((t, title, m, r['error'])); continue
    x = rates(r)
    tot = sum(h for k, (h, n) in x.items() if k != '0'); N = sum(n for k, (h, n) in x.items() if k != '0')
    res = sum(x[k][0] for k in ('12', '-12', '60') if k in x); resN = sum(x[k][1] for k in ('12', '-12', '60') if k in x)
    lt = late(r)
    c = cls[t]; c['machines'] += 1; c['any'] += tot > 0; c['res'] += res > 0; c['late'] += lt > 0
    c['halts'] += tot; c['trials'] += N
    rows.append((t, title, m, '%3d/%4d  residue-keeping %2d/%3d  late %2d  k=0 %d  w=%d' % (tot, N, res, resN, lt, x['0'][0], r['width'])))
for t, c in cls.items():
    print(t, dict(c), 'frac any %.2f res %.2f late %.2f rate %.4f' % (c['any'] / c['machines'], c['res'] / c['machines'], c['late'] / c['machines'], c['halts'] / max(1, c['trials'])))
if '-v' in sys.argv:
    for row in rows:
        if row[0] in ('lemma', 'nearly') or '-a' in sys.argv: print(row[0], '|', row[1][:45], '|', row[2], '|', row[3])
