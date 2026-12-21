#!/usr/bin/env python3
"""Grammar learners for end-turn token lists + closure test with the contract solver."""
import sys, collections, argparse, time
from rs2 import NFA, Solver, report, Fail, parse_tm, fmt_cells

def load(fn, skip=0, maxn=None):
    out = collections.defaultdict(list)
    n = 0
    for ln in open(fn):
        if ln.startswith('HALT'): raise SystemExit('halted')
        n += 1
        if n <= skip: continue
        if maxn and n > skip + maxn: break
        a, b = ln.split(':'); _, st, gap = a.split(); toks = tuple(int(x) for x in b.split())
        out[(ord(st) - 65, int(gap), toks[0])].append(toks)
    return out

def markov(samples, k):
    """forward k-th order Markov grammar: nonterminal = (type, tokens read so far) while fewer than k read, else last k tokens"""
    G = NFA(); types = {}
    for typ, lists in samples.items():
        top = ('Top',) + typ; types[typ] = top
        for toks in lists:
            cur = top
            for i, t in enumerate(toks):
                nx = ('P',) + typ + toks[:i + 1] if i + 1 < k else ('C',) + toks[i + 1 - k:i + 1]
                G.prods[cur].add((t, nx)); cur = nx
            G.prods[cur].add((0, 'END'))
    return G.finish(), types

class WinGrammar:
    """class of a tail = its first k tokens; language = all (k+1)-grams allowed (lists padded with zeros)."""
    def __init__(self, k, grams, starts):
        self.k = k; self.grams = set(grams); self.starts = {t: set(v) for t, v in starts.items()}
        self.c0 = (0,) * k
        self.grams.add((0,) * (k + 1))
        self.pre = collections.defaultdict(set); self.delta = {}
        self.classes = set()
        for g in self.grams:
            p, q = g[:k], g[1:]
            self.pre[p].add((g[0], q)); self.delta[(g[0], q)] = p
            self.classes.add(p); self.classes.add(q)
    def accept(self, typ, N0, c): return c in self.starts.get(typ, ())
    @staticmethod
    def from_samples(samples, k):
        grams = set(); starts = collections.defaultdict(set)
        for typ, lists in samples.items():
            for toks in lists:
                t = toks + (0,) * (k + 1)
                starts[typ].add(t[:k])
                for i in range(len(t) - k): grams.add(t[i:i + k + 1])
        return WinGrammar(k, grams, starts)

def grow(T, G, L, J, rounds=60, verbose=True, **kw):
    """abstract closure: add the grams the solver's return shapes and outcomes need, until nothing is missing"""
    types = {t: t for t in G.starts}
    k = G.k
    for r in range(rounds):
        Sv = Solver(T, G, L=L, J=J, **kw)
        status = None
        try:
            n, bad = Sv.top(types)
            status = 'CLOSED' if not bad else 'BAD'
        except Fail as e:
            status = 'FAIL ' + e.args[0][0]
            if e.args[0][0] == 'halt': return G, Sv, status, r
        new = set((d,) + c for (d, c) in Sv.miss)
        newstarts = set()
        for (typ, w2, c4) in Sv.topmiss:
            if len(w2) == 0: newstarts.add((typ, c4))
        new -= G.grams
        newstarts = set(x for x in newstarts if x[1] not in G.starts[x[0]])
        if verbose: print('     round', r, status, 'grams', len(G.grams), 'new grams', len(new), 'new starts', len(newstarts),
                          'contracts', len(Sv.C), 'shapes', sum(len(x) for x in Sv.C.values())); sys.stdout.flush()
        if status == 'CLOSED': return G, Sv, status, r
        if not new and not newstarts: return G, Sv, status, r
        st = {t: set(v) for t, v in G.starts.items()}
        for (typ, c) in newstarts: st[typ].add(c)
        G = WinGrammar(k, G.grams | new, st)
    return G, Sv, 'ROUNDS', rounds

def try_solve(T, G, types, L, J, **kw):
    Sv = Solver(T, G, L=L, J=J, **kw)
    t0 = time.time()
    try:
        n, bad = Sv.top(types)
    except Fail as e:
        return Sv, ('FAIL ' + e.args[0][0], time.time() - t0)
    return Sv, (('CLOSED' if not bad else 'BAD %d/%d' % (len(bad), n)), time.time() - t0, bad)

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('tm'); ap.add_argument('samples'); ap.add_argument('--mirror', action='store_true')
    ap.add_argument('-k', type=int, nargs='+', default=[1, 2, 3]); ap.add_argument('--skip', type=int, default=30)
    ap.add_argument('-L', type=int, nargs='+', default=[0, 1, 2]); ap.add_argument('-J', type=int, nargs='+', default=[1, 2])
    ap.add_argument('--maxn', type=int, default=None)
    ap.add_argument('--only', default=None)
    ap.add_argument('--win', action='store_true')
    a = ap.parse_args()
    T = parse_tm(a.tm, a.mirror)
    sm = load(a.samples, a.skip, a.maxn)
    if a.only:
        st, g, d = a.only.split(','); sm = {(ord(st) - 65, int(g), int(d)): sm[(ord(st) - 65, int(g), int(d))]}
    print('types', {(chr(65 + s), g, d): len(v) for (s, g, d), v in sm.items()})
    for k in a.k:
        if a.win:
            G0 = WinGrammar.from_samples(sm, k)
            for J in a.J:
                for L in a.L:
                    print('k', k, 'J', J, 'L', L, 'grams', len(G0.grams))
                    G, Sv, status, r = grow(T, G0, L, J, maxword=600, maxshapes=1500, fuel=100000)
                    print('  =>', status, 'grams', len(G.grams))
            continue
        G, types = markov(sm, k)
        print('k', k, 'nonterminals', len(G.prods), 'classes', len(G.classes))
        for J in a.J:
            for L in a.L:
                Sv, res = try_solve(T, G, types, L, J, maxword=600, maxshapes=1500, fuel=100000)
                print('   J', J, 'L', L, res[0], '%.1fs' % res[1], 'contracts', len(Sv.C), 'shapes', sum(len(x) for x in Sv.C.values()))
                if res[0].startswith('BAD'):
                    for b in res[2][:3]: print('       ', str(b)[:300])
                sys.stdout.flush()
