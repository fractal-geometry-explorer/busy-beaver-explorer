"""Learned closure with three zones: front word (first FL tokens), interior tagged n-grams, end word (last ZL tokens).
usage: zlearn.py N FL ZL ROUNDS SAMPLES [MI]"""
import sys, os, pickle, random, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlaws import FastModel, MACHINES, fmt, regular, split, END, bfs
N, FL, ZL, ROUNDS, SAMP = map(int, sys.argv[1:6]); MI = int(sys.argv[6]) if len(sys.argv) > 6 else 0
M = FastModel(MACHINES[MI]); rng = random.Random(int(os.environ.get('SEED', '1')))
def ab(x):
    m, s = x
    if s == 3:
        if m % 2: return 'o1' if m == 1 else ('O1' if m % 4 == 1 else 'O3')
        return 'e2' if m == 2 else ('E2' if m % 4 == 2 else 'E0')
    return (m, s)
BASE = {'O1': 5, 'O3': 3, 'E2': 6, 'E0': 4}
def conc(a):
    a = a[0]
    if isinstance(a, tuple): return a
    if a == 'o1': return (1, 3)
    if a == 'e2': return (2, 3)
    return (BASE[a] + 4 * rng.choice([0, 0, 1, 1, 2, 3, 6]), 3)
def tag(t):
    out = []; slot = 0
    for x in t:
        if slot == 0:
            if regular(x): out.append((ab(x), 'f')); slot = 1
            else: out.append((ab(x), 'd'))
        else: out.append((ab(x), 's')); slot = 0
    return out
class Lang:
    def __init__(s): s.short = set(); s.front = set(); s.grams = set(); s.ends = set()
    def decomp(s, t):
        tt = tuple(tag(t))
        if len(tt) <= FL + ZL + N - 1: return {('short', tt)}
        F, I, Z = tt[:FL], tt[FL:len(tt) - ZL], tt[len(tt) - ZL:]
        out = {('front', F + I[:N - 1])}
        for i in range(len(I) - N + 1): out.add(('gram', I[i:i + N]))
        out.add(('end', I[-(N - 1):] + Z))
        return out
    def add(s, items):
        new = set()
        for k, v in items:
            d = {'short': s.short, 'front': s.front, 'gram': s.grams, 'end': s.ends}[k]
            if v not in d: d.add(v); new.add((k, v))
        return new
    def sample(s):
        if s.short and rng.random() < .15: return rng.choice(sorted(s.short, key=str))
        succ = collections.defaultdict(list)
        for g in s.grams: succ[g[:-1]].append(g[-1])
        endby = collections.defaultdict(list)
        for e in s.ends: endby[e[:N - 1]].append(e)
        fr = rng.choice(s.frontl)
        w = list(fr); ctx = fr[FL:]
        for _ in range(rng.randint(0, 25)):
            if ctx in endby and rng.random() < .15: break
            nx = succ.get(ctx)
            if not nx: break
            a = rng.choice(nx); w.append(a); ctx = ctx[1:] + (a,)
        if ctx not in endby: return None
        e = rng.choice(endby[ctx])
        return tuple(w) + e[N - 1:]
L = Lang()
seen = bfs(M, 100000)
for t in seen: L.add(L.decomp(t))
print('initial', len(L.short), len(L.front), len(L.grams), len(L.ends), flush=True)
for r in range(ROUNDS):
    L.frontl = sorted(L.front, key=str)
    new = set(); halts = []; bad = collections.Counter(); inconsistent = 0
    for _ in range(SAMP):
        w = L.sample()
        if w is None: continue
        t = tuple(conc(a) for a in w)
        if tuple(tag(t)) != w: inconsistent += 1; continue
        U = M.G(t)
        if isinstance(U, str):
            if U == 'HALT': halts.append(fmt(t))
            else: bad[U] += 1
            continue
        for y in (0, 1): new |= L.add(L.decomp(split(U, y)))
    c = collections.Counter(k for k, v in new)
    print('round', r, 'new', dict(c), 'halts', len(halts), halts[:3], dict(bad), 'inconsistent', inconsistent, flush=True)
    if not new and not halts: print('CLOSED (empirically)'); break
pickle.dump(L.__dict__, open(f'zlearn_N{N}_F{FL}_Z{ZL}_m{MI}.pkl', 'wb'))
