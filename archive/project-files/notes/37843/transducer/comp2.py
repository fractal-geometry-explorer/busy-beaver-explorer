"""Closure under the crossing-sequence round (xs.py), with the language given by n-grams of segments.

Old tokens: runs (1..K exact, E/O), '|' = 00110, cursor words ('w' + cells, or 'W' + class + zeros for 1^a 0^b with
a > A1).  A segment is the tuple of tokens between two separators (the first one starts at '^').  The language: the
set of NS-grams of segments, '^' and '$' as ends."""
import sys, os, collections, time, pickle, random
import xs
from xs import behaviours, lreg_behaviours, rreg_ok, rreg_halts, isrun, Loop, aadd, ab
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py')
NS = int(os.environ.get('NS', 3))
K = xs.K; A1 = xs.A1
LB = lreg_behaviours()

def ab1(v): return xs.ab1(v)
def addones(a, b):
    if type(a) is int and type(b) is int: return ab1(a + b)
    return 'O' if (xs.par(a) + xs.par(b)) % 2 else 'E'

class SLang:
    def __init__(s):
        s.G = set(); s.idx = collections.defaultdict(set); s.new = 0; s.bad = []
    def key(s, seq): return tuple(seq[-(NS - 1):]) if len(seq) >= NS - 1 else tuple(seq)
    def addg(s, g):
        if g in s.G: return
        s.G.add(g); s.new += 1
        for i in range(len(g) - 1):
            seg = g[i]
            if type(seg) is tuple and seg and g[i + 1] != '$':
                w = seg[-1]
                if w in ('w110', 'w1110') or (type(w) is str and w[0] == 'W' and len(w) == 3 and w[2] == '0'):
                    s.bad.append(g); break
        if g[0] == '^':
            for k in range(1, len(g)): s.idx[g[:k]].add(g[k])
        if len(g) == NS: s.idx[g[:-1]].add(g[-1])
    def rec(s, segs):
        segs = tuple(segs)
        if len(segs) >= NS:
            for i in range(len(segs) - NS + 1): s.addg(segs[i:i + NS])
        else:
            assert segs[0] == '^' and segs[-1] == '$', segs
            s.addg(segs)
    def nexts(s, seq): return tuple(s.idx.get(s.key(seq), ()))

def split_segs(toks):
    """old tokens (no ends) -> segments"""
    out = [[]]
    for t in toks:
        if t == '|': out.append([])
        else: out[-1].append(t)
    return [tuple(x) for x in out]

# ---- token-level view of the segment language ----
# state: (segctx, cur, i): cur = current segment (tuple), i = index of the next token in it
def tnexts(L, st):
    ctx, cur, i = st
    if i < len(cur): return [(cur[i], (ctx, cur, i + 1))]
    out = []
    for s in L.nexts(ctx):
        if s == '$': out.append(('$', None))
        else: out.append(('|', (L.key(list(ctx) + [s]), s, 0)))
    return out

def tstart(L):
    """first tokens: '^' then the first segment"""
    out = []
    for s in L.nexts(('^',)):
        if s == '$': continue
        st = (L.key(['^', s]), s, 0)
        out.append(st)
    return out

def first_tok(L, st):
    """expand a state at a segment start into (token, next state) pairs; handles empty segments"""
    return tnexts(L, st)

# ---- output: items -> old tokens -> segments ----
SEPI = (0, ('R', 1), 1, 0)
def push(pend, x):
    pend = list(pend)
    if type(x) is tuple and x[0] == 'ONES':
        k = 0
        while pend and pend[-1] == 1: pend.pop(); k += 1
        if pend and type(pend[-1]) is tuple and pend[-1][0] == 'ONES': pend[-1] = ('ONES', addones(pend[-1][1], x[1] if not k else addones(x[1], k)))
        else: pend.append(('ONES', addones(x[1], k) if k else x[1]))
        return pend
    if x == 1 and pend and type(pend[-1]) is tuple and pend[-1][0] == 'ONES':
        pend[-1] = ('ONES', addones(pend[-1][1], 1)); return pend
    if x == 1 and pend and pend[-1] == 1:
        k = 0
        while k < len(pend) and pend[-1 - k] == 1: k += 1
        if k + 1 > A1:
            del pend[-k:]; pend.append(('ONES', ab1(k + 1))); return pend
    if type(x) is tuple and x[0] == 'R':
        if pend and type(pend[-1]) is tuple and pend[-1][0] == 'R': pend[-1] = ('R', aadd(pend[-1][1], x[1]))
        else: pend.append(x)
    elif x == 1 and pend and pend[-1] == 0:
        pend.pop()
        if pend and type(pend[-1]) is tuple and pend[-1][0] == 'R': pend[-1] = ('R', aadd(pend[-1][1], 1))
        else: pend.append(('R', 1))
    else: pend.append(x)
    return pend

def word(buf):
    ones = 0; zeros = 0
    for x in buf:
        if type(x) is tuple: ones = addones(ones, x[1]) if ones else x[1]
        elif x == 1: ones = addones(ones, 1) if ones else 1
        else: zeros += 1
    if type(ones) is int and ones <= A1: return 'w' + '1' * ones + '0' * zeros
    return 'W' + ones + '0' * zeros

def parse(items, final):
    """greedy old-token parse of canonical items.  Returns (tokens, number of items consumed); if not final, stops
    where the parse could still change (keeps at least 4 items, and an unfinished word)."""
    toks = []; i = 0; buf = []; n = len(items); used = 0
    lim = n if final else n - 4
    while i < lim:
        x = items[i]
        if tuple(items[i:i + 4]) == SEPI:
            if buf: toks.append(word(buf)); buf = []
            toks.append('|'); i += 4; used = i; continue
        if type(x) is tuple and x[0] == 'R':
            if buf: toks.append(word(buf)); buf = []
            toks.append(x[1]); i += 1; used = i; continue
        buf.append(x); i += 1
    if final:
        if buf: toks.append(word(buf))
        return toks, n
    return toks, used

class Comp:
    def __init__(s, L): s.L = L; s.halts = []; s.prob = []; s.nnodes = 0

    @staticmethod
    def flag(f, kind):
        if f == 'n': return {'ok': 'n', 'open': 'o', 'halt': 'h'}[kind]
        if f == 'o': return {'open': 'o', 'halt': 'h'}.get(kind)
        if f == 'h': return 'h' if kind == 'ok' else None

    def beh(s, t, cs, start):
        try: return behaviours(t, cs, start)
        except Loop as e: s.prob.append(('loop', t, str(e)[:150])); return ()

    def build(s):
        L = s.L; succ = collections.defaultdict(set); seen = set(); Q = []
        for st in tstart(L):
            for t1, st1 in tnexts(L, st):
                if t1 == '$': continue
                for kind, seq, outc in LB:
                    f0 = {'ok': 'n', 'open': 'o', 'halt': 'h'}[kind]
                    for k2, cr, out in s.beh(t1, seq, True):
                        f2 = s.flag(f0, k2)
                        if f2 is None: continue
                        node = (st1, cr, f2)
                        succ[('START',)].add((tuple(outc) + out, node))
                        if node not in seen: seen.add(node); Q.append(node)
        while Q:
            node = Q.pop(); st, cs, f = node
            for t, st2 in tnexts(L, st):
                if t == '$':
                    if f in ('n', 'h'):
                        for c in rreg_ok(cs): succ[node].add((tuple(c), 'ACC' if f == 'n' else 'HALT'))
                    elif rreg_halts(cs): succ[node].add(((), 'HALT'))
                    continue
                for kind, cr, out in s.beh(t, cs, False):
                    f2 = s.flag(f, kind)
                    if f2 is None: continue
                    n2 = (st2, cr, f2)
                    succ[node].add((out, n2))
                    if n2 not in seen: seen.add(n2); Q.append(n2)
        s.nnodes = len(seen)
        return succ

    def trim(s, succ):
        pred = collections.defaultdict(set)
        for a, es in succ.items():
            for lab, b in es: pred[b].add(a)
        live = {'ACC', 'HALT'}; Q = list(live)
        while Q:
            b = Q.pop()
            for a in pred[b]:
                if a not in live: live.add(a); Q.append(a)
        return live

    def emit(s, succ, live, out):
        # emit state: (node, segctx, curseg, pend items)
        st0 = (('START',), ('^',), (), ())
        seen = {st0}; Q = [st0]
        while Q:
            node, ctx, cur, pend = Q.pop()
            for lab, b in succ.get(node, ()):
                if b not in live: continue
                if b == 'HALT': s.halts.append(node); continue
                p = list(pend)
                for x in lab: p = push(p, x)
                fin = b == 'ACC'
                if fin:
                    while p and p[-1] == 0: p.pop()
                toks, used = parse(p, fin)
                p = p[used:]
                c = ctx; cu = list(cur)
                for t in toks:
                    if t == '|':
                        seq = list(c) + [tuple(cu)]
                        if len(seq) >= NS: out.rec(seq)
                        c = out.key(seq); cu = []
                    else: cu.append(t)
                if fin:
                    seq = list(c) + [tuple(cu), '$']
                    if len(seq) >= NS or seq[0] == '^': out.rec(seq)
                    continue
                stt = (b, c, tuple(cu), tuple(p))
                if stt not in seen:
                    seen.add(stt); Q.append(stt)
                    if len(seen) > 30000000: s.prob.append(('emit too big',)); return len(seen)
        return len(seen)

def cut(L):
    """the first run of the tape may be removed (the budget runs out early)"""
    for g in list(L.G):
        if g[0] == '^' and len(g) > 1 and type(g[1]) is tuple and g[1] and isrun(g[1][0]):
            s1 = g[1][1:]
            if not s1 and len(g) > 2 and g[2] == '$': continue
            L.rec(('^', s1) + g[2:]) if (len(g) == NS or g[-1] == '$') else None

def tape_segs(toks):
    return ['^'] + split_segs(toks) + ['$']

def init(R):
    from tok import Sim
    from scan import segs
    sim = Sim(); sim.run(max_rounds=R)
    g = segs(sim.toks)
    toks = []
    for x in g:
        if type(x) is int: toks.append(ab(x))
        elif x == '|': toks.append('|')
        else:
            w = x.strip('"'); a = len(w) - len(w.lstrip('1'))
            toks.append('w' + w if a <= A1 else 'W' + ab1(a) + w[a:])
    return toks

if __name__ == '__main__':
    R = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    L = SLang(); t0 = init(R); L.rec(tape_segs(t0))
    it = 0
    while True:
        it += 1; a = time.time(); L.new = 0
        c = Comp(L); succ = c.build(); live = c.trim(succ); ne = c.emit(succ, live, L); cut(L)
        nseg = len({x for g in L.G for x in g})
        print(f'iter {it}: {len(L.G)} grams (+{L.new}), {nseg} segments, {c.nnodes} nodes, {len(live)} live, {ne} emit, '
              f'{len(c.halts)} halts, {len(L.bad)} bad, {len(c.prob)} problems, {time.time()-a:.0f}s', flush=True)
        if c.halts: print('HALT', c.halts[:2])
        if L.bad: print('BAD', L.bad[:2])
        if c.prob: print('PROB', c.prob[:2])
        if c.halts or L.new == 0 or it > 400 or len(L.G) > 2000000: break
    pickle.dump(L.G, open(f'cloS_NS{NS}.pkl', 'wb'))
