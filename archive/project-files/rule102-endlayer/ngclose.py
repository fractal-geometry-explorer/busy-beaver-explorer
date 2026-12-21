"""Learned token n-gram closure for the right-end tail map G (free parity).
usage: python3 ngclose.py K N ROUNDS SAMPLES [machine_index]"""
import sys, os, pickle, random, collections
PY = '/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py'
sys.path.insert(0, PY)
from endlaws import FastModel, MACHINES, fmt, regular, split, END

K = int(sys.argv[1]); N = int(sys.argv[2]); Z = int(os.environ.get('ZONE','0')); ROUNDS = int(sys.argv[3]); SAMP = int(sys.argv[4])
MI = int(sys.argv[5]) if len(sys.argv) > 5 else 0
M = FastModel(MACHINES[MI])

def ab(x, d=0):
    m, s = x
    if d >= Z and Z and s == 3:
        m = 'o1' if m == 1 else ('O' if m % 2 else 'E') + str(m % 4)
        return (m, s, 'I')
    if m > K:
        m = ('O' if m % 2 else 'E') + str(m % 4)
    return (m, s)

def conc(a, rng):
    m, s = a[:2]
    if m == 'o1': m = 1
    if isinstance(m, str):
        r = int(m[1]); v = K + 1
        while v % 4 != r: v += 1
        m = v + 4 * rng.choice([0, 0, 0, 1, 2, 5])
    return (m, s)

def tag(t):
    out = []; slot = 0; n = len(t)
    for i, x in enumerate(t):
        a = ab(x, n - 1 - i)
        if slot == 0:
            if regular(x) and x[1] != END: out.append(a + ('f',)); slot = 1
            else: out.append(a + ('d',))
        else:
            out.append(a + ('s',)); slot = 0
    return out

def grams(t):
    tt = [('^',)] * (N - 1) + tag(t)
    return {tuple(tt[i:i + N]) for i in range(len(tt) - N + 1)}

def walk(G, rng, maxlen=40):
    """random tail whose tagged n-grams are all in G (graph walk), ends with an END token"""
    succ = collections.defaultdict(list)
    for g in G: succ[g[:-1]].append(g[-1])
    for _ in range(50):
        ctx = (('^',),) * (N - 1); out = []
        for _ in range(maxlen):
            nx = succ.get(ctx)
            if not nx: break
            a = rng.choice(nx); out.append(a)
            if a[1] == END: return tuple(conc(x[:2], rng) for x in out)
            ctx = ctx[1:] + (a,)
    return None

seen = pickle.load(open('/tmp/seen300k.pkl', 'rb')) if MI == 0 and os.path.exists('/tmp/seen300k.pkl') else None
from endlaws import bfs
if seen is None: seen = bfs(M, 100000)
Gs = set()
for t in seen: Gs |= grams(t)
PK=f'/mnt/project-files/rule102-endlayer/grams_K{K}_N{N}_m{MI}_Z{Z}.pkl'
if os.path.exists(PK): Gs |= pickle.load(open(PK,'rb'))
print('initial', len(Gs))
rng = random.Random(int(os.environ.get('SEED','1')))
for r in range(ROUNDS):
    new = set(); bad = collections.Counter(); badex = {}
    for _ in range(SAMP):
        t = walk(Gs, rng)
        if t is None: continue
        U = M.G(t)
        if isinstance(U, str):
            bad[U] += 1; badex.setdefault(U, fmt(t)); continue
        if (tag(t)[:1] and False): pass
        # check tail tags consistent (tag recomputed from concrete) -- walk may produce inconsistent tags
        for y in (0, 1):
            n = split(U, y)
            g = grams(n) - Gs
            if g: new |= g
    print('round', r, 'new', len(new), dict(bad), list(badex.items())[:3], flush=True)
    for g in list(new)[:8]: print('   ', g)
    Gs |= new
    if r % 5 == 4: pickle.dump(Gs, open(PK + '.tmp', 'wb')); os.replace(PK + '.tmp', PK)
    if not new and not bad: break
pickle.dump(Gs, open(f'/mnt/project-files/rule102-endlayer/grams_K{K}_N{N}_m{MI}_Z{Z}.pkl', 'wb'))
hal = [g for g in Gs for i in range(N - 1) if g[i][0] != '^' and g[i][2] == 'd' and isinstance(g[i][0], (int, str)) and (g[i][0] if isinstance(g[i][0], int) else int(g[i][0][0] == 'E')) and False]
print('final', len(Gs))
