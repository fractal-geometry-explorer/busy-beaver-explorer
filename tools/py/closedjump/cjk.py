"""Closed-jump finder with return context (leads-50-20261207 item 36).

cj.py assumes that a visit outwards in state q always comes back in the same state. On the holdouts that fails in
most attempts ("mismatch": the block outside answers q differently at different times). Here the answer may depend on
the visit's context: the last k (sent, returned) pairs exchanged across the same boundary. A level assumes a table
(context, q) -> return for the level outside it; the level outside checks every entry it is asked for, with the
context computed from its own actual exits. k = 0 is cj.py.

Finding a table: the level is run with a persistent copy of the real tape beyond it, so every call is answered by a
real excursion (true chronological order: the level's own run is exact as long as the levels inside check out). For
every k = 0..K at once the answers are entered in a table keyed by the k-context; a k whose table meets two different
answers for one key is dropped. The first k (still consistent) whose joint state (content, index in the periodic part
of the input, inward context, outward k-context) repeats gives the level: from that point the level is a finite
system under its table, so its outward calls form an eventually periodic word. Learning is only a heuristic; the
certificate is checked independently by verify_cjk.py.

A side's tower closes as in cj.py: 'finite' (a level sends nothing outwards) or 'repeat' (over blank tape, the input
of a level, i.e. its word, its inward k and the inward table on every key level j used, equals that of an earlier
blank level j).

    python3 cjk.py MACHINE [K]        prints a JSON certificate or null
"""
import sys, json
from collections import Counter

sys.setrecursionlimit(10000)

def parse(m):
    T = {}
    for s, blk in enumerate(m.split('_')):
        for r in range(2):
            x = blk[3*r:3*r+3]
            T[(s, r)] = None if x[2] in '-Z' or x[0] == '-' else (int(x[0]), 1 if x[1] == 'R' else -1, ord(x[2]) - 65)
    return T

def sided(T, side):
    return {k: (None if v is None else (v[0], v[1] * side, v[2])) for k, v in T.items()}

class Fail(Exception):
    pass

def canon(u, v):
    u = list(u); v = list(v)
    if not v:
        return tuple(u), ()
    n = len(v)
    for d in range(1, n + 1):
        if n % d == 0 and v[:d] * (n // d) == v:
            v = v[:d]; break
    while u and u[-1] == v[-1]:
        u.pop(); v = v[-1:] + v[:-1]
    return tuple(u), tuple(v)

BLOCK_CAP = 20000      # steps inside one block visit
LEVEL_CAP = 20000      # inputs per level before giving up
HUB_CAP = 20000        # hub calls before giving up
EXC_CAP = 200000       # steps of one learning excursion
LEARN_CAP = 3000000    # total learning steps per level attempt

class Learner:
    """The real tape beyond a boundary (cells: side list, index 0 = first cell outside), kept across calls."""
    def __init__(self, Ts, cells):
        self.Ts = Ts; self.c = {i: x for i, x in enumerate(cells) if x}; self.used = 0
    def __call__(self, q):
        c = self.c; p = 0; s = q; Ts = self.Ts
        for _ in range(EXC_CAP):
            tr = Ts[(s, c.get(p, 0))]
            if tr is None: raise Fail('halt in excursion')
            if tr[0]: c[p] = 1
            else: c.pop(p, None)
            p += tr[1]; s = tr[2]; self.used += 1
            if p < 0:
                if self.used > LEARN_CAP: raise Fail('learn cap')
                return s
        raise Fail('no return')

def push(h, x, k):
    return (h + (x,))[-k:] if k else ()

class Multi:
    """Tables for k = 0..K fed with the same true answers."""
    def __init__(self, K):
        self.K = K; self.alive = list(range(K + 1)); self.tab = {k: {} for k in self.alive}; self.pairs = []
    def ctx(self, k):
        return tuple(self.pairs[-k:]) if k else ()
    def record(self, q, r):
        for k in list(self.alive):
            key = (self.ctx(k), q); t = self.tab[k]
            if key in t and t[key] != r: self.alive.remove(k)
            else: t[key] = r
        self.pairs.append((q, r))
        if not self.alive: raise Fail('context conflict')

CONFIRM_MIN = 200      # after a repeat, keep checking the table against the truth for this many more inputs
CONFIRM_MUL = 3        # ... or this many times the inputs so far, whichever is larger

def run_level(Ts, content, u, v, rin, kin, learner, K):
    """Returns (k, table, used_in, outword). The table of the chosen k must stay consistent with real answers for a
    confirmation stretch after its repeat (a short run says little about returns that change rarely)."""
    M = Multi(K); w = len(content)
    n = 0; cont = tuple(content); hin = (); outs = []; used = set(); seen = {k: {} for k in range(K + 1)}
    cand = None   # (k, s0, n, table copy, used copy, until)
    while True:
        if cand is not None:
            if cand[0] not in M.alive: cand = None
            elif n >= cand[5]: break
        if n < len(u):
            q = u[n]
        elif v:
            idx = (n - len(u)) % len(v)
            if cand is None:
                for k in M.alive:
                    key = (cont, idx, hin, M.ctx(k))
                    if key in seen[k]:
                        cand = (k, seen[k][key], n, dict(M.tab[k]), set(used), n + max(CONFIRM_MIN, CONFIRM_MUL * n)); break
                    seen[k][key] = n
            q = v[idx]
        else:
            cand = (M.alive[0], None, n, dict(M.tab[M.alive[0]]), set(used), n); break
        c = list(cont); p = 0; s = q; calls = []; steps = 0
        while True:
            tr = Ts[(s, c[p])]
            if tr is None: raise Fail('halt in block')
            c[p] = tr[0]; p += tr[1]; s = tr[2]; steps += 1
            if p < 0: break
            if p >= w:
                r = learner(s); M.record(s, r); calls.append(s); s = r; p = w - 1
            if steps > BLOCK_CAP: raise Fail('block loop')
        key = (hin, q)
        if rin.get(key) != s: raise Fail('mismatch')
        used.add(key); hin = push(hin, (q, s), kin)
        outs.append(calls); cont = tuple(c); n += 1
        if n > LEVEL_CAP: raise Fail('level cap')
    kk, s0, n1, tab, used, _ = cand
    outs = outs[:n1]
    if s0 is None:
        word = canon([x for o in outs for x in o], [])
    else:
        word = canon([x for o in outs[:s0] for x in o], [x for o in outs[s0:] for x in o])
    return kk, tab, used, word

def tower(Ts, cells, u, v, rin, kin, widths, K, maxlev=200):
    cells = list(cells)
    while cells and cells[-1] == 0: cells.pop()
    ext = len(cells)
    levels = []; start = 0; blank = []   # blank: (level index, u, v, kin, rin restricted to used keys)
    u, v = canon(u, v)
    while True:
        if not u and not v:
            return dict(levels=levels, close='finite')
        if start >= ext:
            for j, uj, vj, kj, rj in blank:
                if (u, v, kin) == (uj, vj, kj) and all(rin.get(a) == b for a, b in rj.items()):
                    return dict(levels=levels, close='repeat', repeat_from=j)
        if len(levels) >= maxlev: raise Fail('too many levels')
        last = None
        for wl in widths:
            content = tuple(cells[start:start+wl]); content += (0,) * (wl - len(content))
            learner = Learner(Ts, cells[start+wl:])
            try:
                k, tab, used, (nu, nv) = run_level(Ts, content, u, v, rin, kin, learner, K)
                break
            except Fail as ex:
                last = ex
        else:
            raise last
        if start >= ext:
            blank.append((len(levels), u, v, kin, {a: rin[a] for a in used}))
        levels.append(dict(w=wl, k=k, rout=enc_table(tab)))
        u, v, rin, kin = nu, nv, tab, k; start += wl

def enc_table(t):
    return [[[list(x) for x in h], q, r] for (h, q), r in sorted(t.items())]

def hub_run(T, W, p, s, Lcells, Rcells, K):
    """Hub with the same k on both sides, learnt from persistent real excursions."""
    TL = sided(T, -1); TR = sided(T, +1)
    best = None
    for k in range(K + 1):
        try:
            return hub_k(T, TL, TR, W, p, s, Lcells, Rcells, k)
        except Fail as ex:
            best = ex
    raise best

def hub_k(T, TL, TR, W, p, s, Lcells, Rcells, k):
    W = list(W); w = len(W); seen = {}; calls = []
    lr = {-1: Learner(TL, Lcells), +1: Learner(TR, Rcells)}
    tab = {-1: {}, +1: {}}; h = {-1: (), +1: ()}; cand = None
    while True:
        if cand is None:
            key = (tuple(W), p, s, h[-1], h[1])
            if key in seen:
                n = len(calls); cand = (seen[key], n, {sd: dict(tab[sd]) for sd in tab}, n + max(CONFIRM_MIN, CONFIRM_MUL * n))
            else:
                seen[key] = len(calls)
        if cand is not None and len(calls) >= cand[3]: break
        n = 0
        while 0 <= p < w:
            tr = T[(s, W[p])]
            if tr is None: raise Fail('halt in hub')
            W[p] = tr[0]; p += tr[1]; s = tr[2]; n += 1
            if n > BLOCK_CAP: raise Fail('hub loop')
        sd = -1 if p < 0 else +1
        r = lr[sd](s); kk = (h[sd], s)
        if kk in tab[sd] and tab[sd][kk] != r: raise Fail('hub context conflict')
        tab[sd][kk] = r; h[sd] = push(h[sd], (s, r), k)
        calls.append((sd, s)); s = r; p = 0 if sd < 0 else w - 1
        if len(calls) > HUB_CAP: raise Fail('hub cap')
    s0, n1, tab, _ = cand; calls = calls[:n1]
    out = {sd: ([q for d, q in calls[:s0] if d == sd], [q for d, q in calls[s0:] if d == sd]) for sd in (-1, 1)}
    return out, tab, k

WIDTHS = (1, 2, 3, 4, 5, 6, 8, 10, 12)

def certify(T, cells, pos, st, lo_c, hi_c, K, widths=WIDTHS):
    W = [cells.get(x, 0) for x in range(lo_c, hi_c + 1)]
    mn = min(list(cells) + [pos]); mx = max(list(cells) + [pos])
    Lcells = [cells.get(x, 0) for x in range(lo_c - 1, mn - 1, -1)]
    Rcells = [cells.get(x, 0) for x in range(hi_c + 1, mx + 1)]
    streams, tab, k = hub_run(T, W, pos - lo_c, st, Lcells, Rcells, K)
    sides = {}
    for sd, cl in ((-1, Lcells), (+1, Rcells)):
        u, v = streams[sd]
        last = None
        for ws in [(x,) for x in widths] + [tuple(range(1, 17))]:
            try:
                sides[sd] = tower(sided(T, sd), cl, u, v, tab[sd], k, ws, K); break
            except Fail as ex:
                last = ex
        else:
            raise Fail('side %d: %s' % (sd, last))
    return dict(W=''.join(map(str, W)), head=pos - lo_c, state='ABCDEF'[st], k=k,
                left=''.join(map(str, Lcells)), right=''.join(map(str, Rcells)),
                retL=enc_table(tab[-1]), retR=enc_table(tab[1]), L=sides[-1], R=sides[+1])

def direct(T, cells, pos, st, n, cb=None):
    for i in range(n):
        tr = T[(st, cells.get(pos, 0))]
        if tr is None: return pos, st, i, True
        cells[pos] = tr[0]; pos += tr[1]; st = tr[2]
        if cb: cb(pos, st)
    return pos, st, n, False

HUBS = ((0, 0), (1, 1), (0, 1), (1, 0), (1, 2), (2, 1), (2, 2), (3, 3), (4, 4), (6, 6), (8, 8))

def search(m, K=4, checkpoints=(1000, 10000, 100000, 1000000, 4000000), hubw=HUBS, stats=None, widths=WIDTHS):
    T = parse(m); cells = {}; pos = 0; st = 0; t = 0
    for cp in checkpoints:
        cnt = Counter()
        pos, st, n, h = direct(T, cells, pos, st, cp - t, cb=lambda p, s: cnt.__setitem__(p, cnt[p] + 1))
        t += n
        if h: return dict(halt=t)
        hot = [p for p, _ in cnt.most_common(3)]
        for target in hot[:2]:
            c2 = dict(cells); p2, s2, t2 = pos, st, t
            for _ in range(100000):
                if p2 == target: break
                tr = T[(s2, c2.get(p2, 0))]
                if tr is None: break
                c2[p2] = tr[0]; p2 += tr[1]; s2 = tr[2]; t2 += 1
            if p2 != target: continue
            for a, b in hubw:
                try:
                    c = certify(T, c2, p2, s2, p2 - a, p2 + b, K, widths)
                except Fail as ex:
                    if stats is not None: stats[str(ex)[:40]] += 1
                    continue
                c.update(machine=m, t=t2)
                return c
    return None

if __name__ == '__main__':
    m = sys.argv[1]; K = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    print(json.dumps(search(m, K)))
