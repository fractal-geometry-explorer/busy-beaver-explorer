"""Closure of end zones (last k tokens, sizes abstract) under G with any realistic prefix in front.
usage: zones.py K SAMPLES_PER_ZONE ROUNDS [MI]"""
import sys, os, pickle, random, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlaws import FastModel, MACHINES, fmt, regular, split, END, bfs
K, S, R = map(int, sys.argv[1:4]); MI = int(sys.argv[4]) if len(sys.argv) > 4 else 0
X = int(os.environ.get('EXACT', '7'))
M = FastModel(MACHINES[MI]); rng = random.Random(int(os.environ.get('SEED', '1')))
def ab(x):
    m, s = x
    if s == 3 and m > X: return ('O' if m % 2 else 'E') + str(m % 4)
    return x
def conc(a):
    if isinstance(a, tuple): return a
    r = int(a[1]); v = X + 1
    while v % 4 != r: v += 1
    return (v + 4 * rng.choice([0, 0, 1, 2, 4, 9]), 3)
seen = pickle.load(open('seen300k.pkl', 'rb')) if MI == 0 else bfs(M, 100000)
def jc(p):
    """class of the junction: the last token of the prefix (abstract) and its slot tag"""
    slot = 0; tg = None
    for x in p:
        if slot == 0:
            if regular(x): tg = 'f'; slot = 1
            else: tg = 'd'
        else: tg = 's'; slot = 0
    return (ab(p[-1]), tg)
J = int(os.environ.get('JUNC', '1'))
prefixes = collections.defaultdict(set); zones = {}
for t in seen:
    if len(t) > K + J:
        p = t[:-K]; prefixes[jc(p)[:J+1]].add(p)
        z = (jc(p)[:J+1],) + tuple(ab(x) for x in t[-K:]); zones.setdefault(z, 'bfs')
prefixes = {k: list(v) for k, v in prefixes.items()}
print('zones from bfs', len(zones), 'prefix classes', len(prefixes), flush=True)
emitted = collections.Counter()
for r in range(R):
    new = {}; halts = []; bad = collections.Counter()
    for z in list(zones):
        for _ in range(S):
            pl = prefixes.get(z[0])
            if not pl: continue
            p = rng.choice(pl)
            t = p + tuple(conc(a) for a in z[1:])
            U = M.G(t)
            if isinstance(U, str):
                if U == 'HALT': halts.append((fmt(p), z, fmt(t)))
                else: bad[U] += 1
                continue
            if len(U) < K + J + 1: continue
            nz = (jc(U[:-K])[:J+1],) + tuple(ab(x) for x in U[-K:])
            if nz not in zones and nz not in new: new[nz] = (z, fmt(t), fmt(U))
    print('round', r, 'zones', len(zones), 'new', len(new), 'halts', len(halts), dict(bad), flush=True)
    for h in halts[:3]: print('   HALT prefix', h[0][:60], 'zone', h[1], '\n        tape', h[2][:150])
    for nz, v in list(new.items())[:4]: print('   new', nz, '<-', v[0], '|', v[1][-80:], '->', v[2][-80:])
    zones.update(new)
    if not new and not halts: print('CLOSED (empirically)'); break
pickle.dump(zones, open(f'zones_K{K}_X{X}_m{MI}.pkl', 'wb'))
