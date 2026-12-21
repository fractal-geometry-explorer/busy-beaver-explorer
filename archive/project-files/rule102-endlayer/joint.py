"""Joint check of the candidate invariant  tail = front (2 tokens) + interior (5-gram grammar) + zone (in the closed
zone set): random members, one round trip, both parities; report halts and members that leave the candidate.
usage: joint.py ZONEPKL SAMPLES [MI]"""
import sys, os, pickle, random, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlaws import FastModel, MACHINES, fmt, regular, split, END
K, DZ, NG = 10, 9, 5
ZP = sys.argv[1]; N = int(sys.argv[2]); MI = int(sys.argv[3]) if len(sys.argv) > 3 else 0
M = FastModel(MACHINES[MI]); rng = random.Random(11)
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
    out = []; slot = 0
    for c in w:
        reg = c in ('1', '3', 'O1', 'O3')
        if slot == 0:
            if reg: out.append((c, 'f')); slot = 1
            else: out.append((c, 'd'))
        else: out.append((c, 's')); slot = 0
    return out
SP = 'seen300k.pkl' if MI == 0 else f'seen300k_m{MI}.pkl'
seen = pickle.load(open(SP, 'rb'))
T5 = set()
for t in seen:
    tg = tagw([cls(x) for x in t]); n = len(t)
    for i in range(2, n - DZ - NG + 1): T5.add(tuple(tg[i:i + NG]))
Z = set(pickle.load(open(ZP, 'rb')))
print('T5', len(T5), 'zones', len(Z))
succ = collections.defaultdict(list)
for g in T5: succ[g[:-1]].append(g[-1])
def member(t):
    """reasons t is outside the candidate (empty = inside)"""
    w = [cls(x) for x in t]; tg = tagw(w); n = len(t); why = []
    if n >= K and tuple(w[-K:]) not in Z: why.append('zone')
    for i in range(2, n - DZ - NG + 1):
        if tuple(tg[i:i + NG]) not in T5: why.append(('gram', i, n)); break
    return why
longs = [t for t in seen if len(t) >= 2 + NG + K]
stats = collections.Counter(); ex = {}
for it in range(N):
    base = rng.choice(longs)
    w = [cls(x) for x in base]; tg = tagw(w)
    # keep the front and the first NG-1 interior tokens, walk on, then try to land on a zone
    pre = tg[:2 + NG - 1]; ctx = tuple(tg[2:2 + NG - 1]); walk = list(pre)
    for _ in range(rng.randint(0, 20)):
        nx = succ.get(ctx)
        if not nx: break
        a = rng.choice(nx); walk.append(a); ctx = ctx[1:] + (a,)
    zl = rng.choice(list(Z)) if rng.random() < 0.5 else tuple(w[-K:])
    cand = [c for c, _ in walk] + list(zl)
    t = tuple(conc(c) for c in cand)
    if member(t):
        stats['sample not in candidate'] += 1; continue
    stats['samples'] += 1
    U = M.G(t)
    if isinstance(U, str):
        stats[U] += 1; ex.setdefault(U, fmt(t)); continue
    for y in (0, 1):
        n2 = split(U, y)
        why = member(n2)
        for r in why:
            k = r if isinstance(r, str) else r[0]
            stats['leaves: ' + k] += 1
            ex.setdefault(k, (fmt(t), fmt(n2), r))
print(dict(stats))
for k, v in ex.items(): print(k, v)
