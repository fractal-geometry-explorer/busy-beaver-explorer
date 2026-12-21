"""End-zone closure; the left side is any word of the interior trigram grammar (from the BFS tails, positions
>= 2 from the front and >= DZ from the end, sizes as classes).  Interfaces as in ezone.py, but each is allowed only if
the junction (prefix tokens + first two zone tokens) is made of interior trigrams.
usage: ezone3.py K SAMPLES MAXZONES DZ [MI]"""
import sys, os, pickle, random, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlaws import FastModel, MACHINES, fmt, regular, split, END
from endlayer import parse
K, S, LIM, DZ, NG = map(int, sys.argv[1:6]); MI = int(sys.argv[6]) if len(sys.argv) > 6 else 0
M = FastModel(MACHINES[MI]); rng = random.Random(int(os.environ.get('SEED', '1')))
IFACES = {'second': '1', 'second3': '3', 'secondO1': '5', 'S2': '3_2', 'T2': '1 3_0', 'eF2': '2', 'eF4': '4',
          'eF6': '6', 'eF8': '8', 'TF': '3_0', 'SF': '1 3_2'}
IF = {k: parse(v) for k, v in IFACES.items()}
def cls(x):
    m, s = x
    if s == 3:
        if m % 2: return {1: '1', 3: '3'}.get(m, 'O' + str(m % 4))
        return {2: '2', 4: '4'}.get(m, 'E' + str(m % 4))
    return x
def conc(c):
    if isinstance(c, tuple): return c
    if c in ('1', '3', '2', '4'): return (int(c), 3)
    base = {'O1': 5, 'O3': 7, 'E2': 6, 'E0': 8}[c]
    return (base + 4 * rng.choice([0, 0, 1, 2, 3, 5]), 3)
def tagw(w):
    """w: abstract tokens; tags f/s/d from the front of w"""
    out = []; slot = 0
    for c in w:
        reg = c in ('1', '3', 'O1', 'O3')
        if slot == 0:
            if reg: out.append((c, 'f')); slot = 1
            else: out.append((c, 'd'))
        else: out.append((c, 's')); slot = 0
    return out
from endlaws import bfs
SP = 'seen300k.pkl' if MI == 0 else f'seen300k_m{MI}.pkl'
if not os.path.exists(SP): pickle.dump(bfs(M, 300000), open(SP, 'wb'))
seen = pickle.load(open(SP, 'rb'))
T3 = set(); T3first = set()
for t in seen:
    tg = tagw([cls(x) for x in t]); n = len(t)
    for i in range(2, n - DZ - NG + 1):
        T3.add(tuple(tg[i:i + NG]))
print('interior trigrams', len(T3))
starts = set(g[1:] for g in T3 if g[1][1] in 'fd')
lefts = set(g[1:] for g in T3)   # (z0, z1) that can start a unit after some interior token
def junction_ok(name, z):
    if len(z) < NG: return True
    if name == 'first':
        return tuple(tagw(z[:NG - 1])) in starts
    w = [cls(x) for x in IF[name]] + list(z[:NG - 1])
    tg = tagw(w)
    if tuple(tg[:NG - 1]) not in lefts: return False
    return all(tuple(tg[i:i + NG]) in T3 for i in range(len(tg) - NG + 1))
start = (cls((2, END)),)
zones = {start: None}; q = collections.deque([start]); halts = []; bad = collections.Counter(); used = collections.Counter()
while q and len(zones) < LIM:
    z = q.popleft()
    names = ['first'] + (list(IF) if len(z) >= K else [])
    for name in names:
        if len(z) >= K and not junction_ok(name, z): continue
        used[name] += 1
        pre = IF.get(name, ())
        for _ in range(S):
            t = pre + tuple(conc(c) for c in z)
            U = M.G(t)
            if isinstance(U, str):
                if U == 'HALT':
                    halts.append((name, z, fmt(t)))
                    if len(halts) <= 3:
                        print('HALT', name, fmt(t)); x = z
                        while zones.get(x): print('   <-', zones[x]); x = zones[x][1]
                        sys.stdout.flush()
                else: bad[U] += 1
                continue
            nz = tuple(cls(x) for x in U[-K:])
            if nz not in zones: zones[nz] = (name, z, fmt(t), fmt(U)); q.append(nz)
print('zones', len(zones), 'queue', len(q), 'halts', len(halts), dict(bad))
print('interfaces used', dict(used))
print(collections.Counter(h[0] for h in halts))
pickle.dump(zones, open(f'ezone4_K{K}_D{DZ}_N{NG}_m{MI}_S{S}_seed{os.environ.get("SEED","1")}.pkl', 'wb'))
