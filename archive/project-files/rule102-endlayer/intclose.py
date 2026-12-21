"""Is the interior grammar (tagged bigrams, sizes as classes, positions >= F from the front and >= Z from the end)
closed?  Random interior words (bigram walks) are glued between real fronts and real ends; G; check the interior of
the image.  usage: intclose.py F Z ROUNDS SAMPLES"""
import sys, os, pickle, random, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlaws import FastModel, MACHINES, fmt, regular, split, END
F, Z, R, S = map(int, sys.argv[1:5])
M = FastModel(MACHINES[0]); rng = random.Random(5)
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
    return (base + 4 * rng.choice([0, 0, 1, 2, 3, 5, 10]), 3)
def tagged(t):
    out = []; slot = 0
    for x in t:
        if slot == 0:
            if regular(x): out.append((cls(x), 'f')); slot = 1
            else: out.append((cls(x), 'd'))
        else: out.append((cls(x), 's')); slot = 0
    return out
def interior_bigrams(t):
    tg = tagged(t); n = len(t)
    return {(tg[i], tg[i + 1]) for i in range(F, n - Z - 1)}
seen = pickle.load(open('seen300k.pkl', 'rb'))
B = set()
for t in seen: B |= interior_bigrams(t)
print('interior bigrams', len(B))
for b in sorted(B, key=str): pass
long_tails = [t for t in seen if len(t) > F + Z + 6]
for r in range(R):
    succ = collections.defaultdict(list)
    for a, b in B: succ[a].append(b)
    new = {}; halts = 0
    for _ in range(S):
        base = rng.choice(long_tails)
        tg = tagged(base)
        # walk from the tagged token at position F-1 of base for a random length, then try to rejoin base's suffix
        cur = tg[F]; w = [cur]
        target = tg[len(base) - Z - 1]
        ok = False
        for _ in range(rng.randint(2, 30)):
            nx = succ.get(cur)
            if not nx: break
            cur = rng.choice(nx); w.append(cur)
        # rejoin: need (cur, target-successor) bigram; pick a suffix start j >= len-Z-1 whose token follows cur
        j0 = len(base) - Z - 1
        if (cur, tg[j0]) not in B: continue
        t = base[:F] + tuple(conc(c[0]) for c in w) + base[j0:]
        if [x[1] for x in tagged(t)[F:F + len(w)]] != [c[1] for c in w]: continue
        U = M.G(t)
        if isinstance(U, str):
            halts += U == 'HALT'; continue
        for y in (0, 1):
            for g in interior_bigrams(split(U, y)) - B:
                new.setdefault(g, (fmt(t), fmt(U)))
    print('round', r, 'new', len(new), 'halts', halts, flush=True)
    for g, v in list(new.items())[:6]: print('   ', g, '\n      ', v[0][:120], '\n    ->', v[1][:120])
    B |= set(new)
    if not new: print('CLOSED (empirically)'); break
