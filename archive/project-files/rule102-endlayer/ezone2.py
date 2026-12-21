"""End-zone closure with an arbitrary left side.
The zone is the last K tokens of the tail (sizes as classes: 1, 3, O1 = 1 mod 4 >= 5, O3 = 3 mod 4 >= 7; 2, 4,
E2 = 2 mod 4 >= 6, E0 = 0 mod 4 >= 8; other tokens exact).  The left side can do one of a fixed list of things to
the zone in a round trip (interfaces): nothing; sweep it from a first or a second slot; sweep it twice after a short
gap or a (1, 3_0) pair; or freeze just in front of it after an even group, a 3_0 or a (1, 3_2) pair, which changes
its first token.  Each interface is realised by a concrete prefix.  usage: ezone.py K SAMPLES MAXZONES [MI]"""
import sys, os, pickle, random, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlaws import FastModel, MACHINES, fmt, regular, split, END
from endlayer import parse
K, S, LIM = map(int, sys.argv[1:4]); MI = int(sys.argv[4]) if len(sys.argv) > 4 else 0
M = FastModel(MACHINES[MI]); rng = random.Random(int(os.environ.get('SEED', '1')))
IFACES = {'first': '', 'second': '1', 'second3': '3', 'S2': '3_2', 'T2': '1 3_0', 'eF2': '2', 'eF4': '4', 'eF6': '6',
          'eF8': '8', 'TF': '3_0', 'SF': '1 3_2', 'SS': '1 3_2 1'}
IF = {k: parse(v) if v else () for k, v in IFACES.items()}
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
start = (cls((2, END)),)
zones = {start: None}; q = collections.deque([start]); halts = []; bad = collections.Counter()
while q and len(zones) < LIM:
    z = q.popleft()
    for name, pre in IF.items():
        z0 = z[0]; odd = z0 in ('1', '3', 'O1', 'O3'); ev = z0 in ('2', '4', 'E2', 'E0')
        if len(z) >= K:   # the zone has a left neighbour: junction rules of the interior grammar
            if name == 'SS' and z0 != '1': continue
            if name == 'SF' and not (odd and z0 != '1'): continue
            if name == 'S2' and not odd: continue
            if name in ('T2', 'TF') and not ev: continue
            if name.startswith('eF') and not (odd or ev): continue
            if name == 'second3' and not (odd or ev): continue
        elif name != 'first': continue
        for _ in range(S):
            t = pre + tuple(conc(c) for c in z)
            U = M.G(t)
            if isinstance(U, str):
                if U == 'HALT':
                    halts.append((name, z, fmt(t)))
                    if len(halts) <= 5:
                        print('HALT', name, fmt(t)); x = z
                        while zones.get(x): print('   <-', zones[x]); x = zones[x][1]
                        sys.stdout.flush()
                else: bad[U] += 1
                continue
            nz = tuple(cls(x) for x in U[-K:])
            if nz not in zones: zones[nz] = (name, z, fmt(t), fmt(U)); q.append(nz)
print('zones', len(zones), 'queue', len(q), 'halts', len(halts), dict(bad))
print(collections.Counter(h[0] for h in halts))
pickle.dump(zones, open(f'ezone_K{K}_m{MI}.pkl', 'wb'))
