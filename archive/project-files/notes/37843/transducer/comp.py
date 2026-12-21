"""Closure of n-gram languages under the crossing-sequence round transducer (xs.py) and the cut."""
import sys, os, collections, time, pickle
import xs
from xs import behaviours, lreg_behaviours, rreg_ok, rreg_halts, isrun, isword, aadd, Loop
sys.argv = sys.argv[:1] + sys.argv[1:]
import tr3
from tr3 import Lang, cut, N, toks_of, ab

LB = lreg_behaviours()

PROBS = collections.Counter()
def addones(a, b):
    if type(a) is int and type(b) is int: return xs.ab1(a + b)
    return 'O' if (xs.par(a) + xs.par(b)) % 2 else 'E'

def push(pend, x):
    pend = list(pend)
    if type(x) is tuple and x[0] == 'ONES':
        if pend and pend[-1] == 0: PROBS['0 before ONES'] += 1
        if pend and type(pend[-1]) is tuple and pend[-1][0] == 'ONES': pend[-1] = ('ONES', addones(pend[-1][1], x[1]))
        else:
            k = 0
            while pend and pend[-1] == 1: pend.pop(); k += 1
            pend.append(('ONES', addones(x[1], k)))
        return pend
    if x == 1 and pend and type(pend[-1]) is tuple and pend[-1][0] == 'ONES':
        pend[-1] = ('ONES', addones(pend[-1][1], 1)); return pend
    if x == 1 and pend and pend[-1] == 1:
        k = 0
        while k < len(pend) and pend[-1 - k] == 1: k += 1
        if k + 1 > xs.A1:
            del pend[-k:]; pend.append(('ONES', xs.ab1(k + 1))); return pend
    if type(x) is tuple and x[0] == 'R':
        if pend and type(pend[-1]) is tuple: pend[-1] = ('R', aadd(pend[-1][1], x[1]))
        else: pend.append(x)
    elif x == 1 and pend and pend[-1] == 0:
        pend.pop()
        if pend and type(pend[-1]) is tuple: pend[-1] = ('R', aadd(pend[-1][1], 1))
        else: pend.append(('R', 1))
    else: pend.append(x)
    return pend

def word(buf):
    ones = 0; zeros = 0; n = 0
    for x in buf:
        n += 1
        if type(x) is tuple: ones = addones(ones, x[1]) if ones else x[1]
        elif x == 1:
            if zeros: PROBS['1 after 0 in word'] += 1
            ones = addones(ones, 1) if ones else 1
        else: zeros += 1
    if type(ones) is int and ones <= xs.A1: return ('w' + '1' * ones + '0' * zeros, n)
    return ('W' + ones + '0' * zeros, n)

def tokens(items):
    out = []; buf = []
    for x in items:
        if type(x) is tuple and x[0] == 'R':
            if buf: out.append(word(buf)); buf = []
            out.append((x[1], 1))
        else: buf.append(x)
    if buf: out.append(word(buf))
    return out

class Comp:
    def __init__(s, L):
        s.L = L; s.halts = []; s.prob = []; s.nnodes = 0

    def build(s):
        """forward product graph; nodes (lkey, cs, flag); edges (node, label, node2); ACC terminal"""
        L = s.L
        succ = collections.defaultdict(set)
        start = []
        firsts = [t for t in L.nexts(('^',)) if t != '$']
        for t1 in firsts:
            k1 = L.key(['^', t1])
            for kind, seq, outc in LB:
                flag = {'ok': 'n', 'open': 'o', 'halt': 'h'}[kind]
                try: bs = behaviours(t1, seq, True)
                except Loop as e: s.prob.append(('loop', t1, str(e)[:200])); continue
                for k2, cr, out in bs:
                    f2 = s.flag(flag, k2)
                    if f2 is None: continue
                    node = (k1, cr, f2)
                    lab = tuple(outc) + out
                    succ[('START',)].add((lab, node))
        seen = set(); Q = [n for _, n in succ[('START',)]]
        for n in Q: seen.add(n)
        while Q:
            node = Q.pop(); k, cs, f = node
            for t in L.nexts(k):
                if t == '$':
                    if f == 'n':
                        for c in rreg_ok(cs): succ[node].add((tuple(c), 'ACC'))
                    elif f == 'h':
                        for c in rreg_ok(cs): succ[node].add((tuple(c), 'HALT'))
                    else:
                        if rreg_halts(cs): succ[node].add(((), 'HALT'))
                    continue
                try: bs = behaviours(t, cs, False)
                except Loop as e: s.prob.append(('loop', t, str(e)[:200])); continue
                k2 = L.key(list(k) + [t])
                for kind, cr, out in bs:
                    f2 = s.flag(f, kind)
                    if f2 is None: continue
                    n2 = (k2, cr, f2)
                    succ[node].add((out, n2))
                    if n2 not in seen: seen.add(n2); Q.append(n2)
        s.nnodes = len(seen)
        return succ

    @staticmethod
    def flag(f, kind):
        if f == 'n': return {'ok': 'n', 'open': 'o', 'halt': 'h'}[kind]
        if f == 'o': return {'open': 'o', 'halt': 'h'}.get(kind)
        if f == 'h': return 'h' if kind == 'ok' else None

    def trim(s, succ):
        pred = collections.defaultdict(set)
        for a, es in succ.items():
            for lab, b in es: pred[b].add(a)
        live = set(); Q = ['ACC', 'HALT']
        live.update(Q)
        while Q:
            b = Q.pop()
            for a in pred[b]:
                if a not in live: live.add(a); Q.append(a)
        # halts: is HALT reachable from START?
        return live

    def emit(s, succ, live, out):
        """walk the trimmed graph with the output canonicaliser; record grams into out (a Lang)."""
        if 'HALT' in live and ('START',) in live:
            # find whether a START->HALT path exists
            pass
        st0 = (('START',), ('^',), ())
        seen = {st0}; Q = [st0]
        while Q:
            node, ctx, pend = Q.pop()
            for lab, b in succ.get(node, ()):
                if b not in live: continue
                if b == 'HALT':
                    s.halts.append((node, ctx)); continue
                p = list(pend)
                for x in lab: p = push(p, x)
                c = ctx
                if b == 'ACC':
                    while p and p[-1] == 0: p.pop()
                    toks = [t for t, _ in tokens(p)] + ['$']
                    out.rec(list(c) + toks, ('round',)) if len(c) + len(toks) >= N or c[0] == '^' else None
                    continue
                tk = tokens(p)
                # finalize all but the last two tokens
                if len(tk) > 2:
                    fin = tk[:-2]; ncells = 0
                    # rebuild pend from the remaining items: drop items belonging to finalized tokens
                    nfin = sum(1 if type(t) is not str else 0 for t, _ in fin)
                    # count items: runs are one item, words are len cells
                    cnt = sum(n for t, n in fin)
                    p = p[cnt:]
                    seq = list(c) + [t for t, _ in fin]
                    if len(seq) >= N or (seq and seq[0] == '^' and False): out.rec(seq, ('round',))
                    c = out.key(seq)
                stt = (b, c, tuple(p))
                if stt not in seen:
                    seen.add(stt); Q.append(stt)
                    if len(seen) > 30000000: s.prob.append(('emit too big',)); return len(seen)
        return len(seen)

def init(R):
    from tok import Sim
    sim = Sim(); sim.run(max_rounds=R)
    return ['^'] + [ab(x) if type(x) is int else x for x in toks_of(sim.toks)] + ['$']

if __name__ == '__main__':
    R = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    L = Lang(); t0 = init(R); L.rec(t0, 'init')
    it = 0
    while True:
        it += 1; a = time.time(); L.new = 0
        c = Comp(L); succ = c.build(); live = c.trim(succ)
        L2 = L  # record into the same language
        ne = c.emit(succ, live, L2); cut(L)
        print(f'iter {it}: {len(L.G)} grams (+{L.new}), {c.nnodes} nodes, {len(live)} live, {ne} emit states, '
              f'{len(c.halts)} halts, {len(L.bad)} bad, {len(c.prob)} problems, {time.time()-a:.0f}s', flush=True)
        if PROBS: print('   PROBS', dict(PROBS))
        if c.halts: print('HALT', c.halts[:2])
        if L.bad: print('BAD', L.bad[:3])
        if c.prob: print('PROB', c.prob[:3])
        al = collections.Counter(t for g in L.G for t in g)
        print('   alphabet', len(al), sorted([t for t in al if isword(t)], key=len)[-8:], flush=True)
        if c.halts or L.new == 0 or it > 400 or len(L.G) > 2000000: break
    pickle.dump((L.G, L.par), open(f'cloxs_N{N}.pkl', 'wb'))
