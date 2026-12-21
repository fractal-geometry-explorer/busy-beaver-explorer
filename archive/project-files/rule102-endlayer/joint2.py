"""Iterated joint learning: candidate = front(2) + interior 5-grams + zone (last 10 tokens, classes).  Each round
samples members, applies G and both splits, and adds new interior grams and zones; new zones are also closed under
the zone interfaces of ezone4.  Stops when a round adds nothing.  usage: joint2.py SAMPLES ROUNDS [MI]"""
import sys, os, pickle, random, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlaws import FastModel, MACHINES, fmt, regular, split, END
K, DZ, NG = 10, 9, 5
N = int(sys.argv[1]); R = int(sys.argv[2]); MI = int(sys.argv[3]) if len(sys.argv) > 3 else 0
M = FastModel(MACHINES[MI]); rng = random.Random(int(os.environ.get('SEED', '5')))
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
ST = f'joint2_m{MI}.pkl'
if os.path.exists(ST):
    T5, Z, FR, SHORT = pickle.load(open(ST, 'rb'))
else:
    T5 = set(); Z = set(); FR = set(); SHORT = set()
    for t in seen:
        w = [cls(x) for x in t]; tg = tagw(w); n = len(t)
        for i in range(2, n - DZ - NG + 1): T5.add(tuple(tg[i:i + NG]))
        if n >= K: Z.add(tuple(w[-K:]))
        if n >= 2 + NG + K: FR.add(tuple(tg[:2 + NG - 1]))
        if n < 2 + NG + K: SHORT.add(tuple(w))
    Z |= set(pickle.load(open('ezone4_K10_D9_N5_m0.pkl', 'rb')))
def items(t):
    w = [cls(x) for x in t]; tg = tagw(w); n = len(t); out = []
    if n < 2 + NG + K: out.append(('short', tuple(w))); return out
    out.append(('front', tuple(tg[:2 + NG - 1])))
    out.append(('zone', tuple(w[-K:])))
    for i in range(2, n - DZ - NG + 1): out.append(('gram', tuple(tg[i:i + NG])))
    return out
def has(k, v): return v in {'short': SHORT, 'front': FR, 'zone': Z, 'gram': T5}[k]
def add(k, v): {'short': SHORT, 'front': FR, 'zone': Z, 'gram': T5}[k].add(v)
for r in range(R):
    succ = collections.defaultdict(list)
    for g in T5: succ[g[:-1]].append(g[-1])
    FRl = list(FR); Zl = list(Z); SHl = list(SHORT)
    new = collections.Counter(); halts = []; tried = 0; bad = collections.Counter()
    for it in range(N):
        if rng.random() < 0.1:
            cand = list(rng.choice(SHl))
        else:
            walk = list(rng.choice(FRl)); ctx = tuple(walk[2:])
            for _ in range(rng.randint(0, 24)):
                nx = succ.get(ctx)
                if not nx: break
                a = rng.choice(nx); walk.append(a); ctx = ctx[1:] + (a,)
            cand = [c for c, _ in walk] + list(rng.choice(Zl))
        t = tuple(conc(c) for c in cand)
        if any(not has(k, v) for k, v in items(t)): continue
        tried += 1
        U = M.G(t)
        if isinstance(U, str):
            if U == 'HALT': halts.append(fmt(t))
            else: bad[U] += 1
            continue
        for y in (0, 1):
            for k, v in items(split(U, y)):
                if not has(k, v): add(k, v); new[k] += 1
    print(f'round {r}: tried {tried}, new {dict(new)}, halts {len(halts)} {halts[:2]} {dict(bad)}; sizes T5 {len(T5)} Z {len(Z)} FR {len(FR)} SHORT {len(SHORT)}', flush=True)
    pickle.dump((T5, Z, FR, SHORT), open(ST + '.tmp', 'wb')); os.replace(ST + '.tmp', ST)
    if not new and not halts: print('CLOSED (empirically)'); break
