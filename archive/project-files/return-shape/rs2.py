#!/usr/bin/env python3
"""Return-shape contract solver over a token grammar (v2).
Grammar: NFA over tokens (token d = cells 1^d 0), productions N -> d N'.  'END' derives 0 0 0 ... (blank).
Tail classes = states of the reverse subset automaton: class(R) = set of nonterminals deriving R.
Contract C(S,c) = set of (S', word, c'): S entering a tail of class c at its first cell leaves to the left in S'
with the tail rewritten to word + (tail of class c').  Least fixpoint.  A reachable halting transition = failure."""
import sys, collections
from rsl import parse_tm, Fail, fmt_cells

class NFA:
    def __init__(self):
        self.prods = collections.defaultdict(set)   # N -> set of (tok, N')
        self.n = 0
        self.prods['END'].add((0, 'END'))
    def fresh(self):
        self.n += 1; return '_%d' % self.n
    def add(self, N, toks, N2):
        """N -> toks N2 (toks a nonempty list, or empty for an epsilon alias)"""
        cur = N
        if not toks:
            self.eps = getattr(self, 'eps', [])
            self.eps.append((N, N2)); return
        for i, t in enumerate(toks):
            nx = N2 if i == len(toks) - 1 else self.fresh()
            self.prods[cur].add((t, nx)); cur = nx
    def close_eps(self):
        eps = getattr(self, 'eps', [])
        ch = True
        while ch:
            ch = False
            for (N, N2) in eps:
                for pr in list(self.prods[N2]):
                    if pr not in self.prods[N]: self.prods[N].add(pr); ch = True
    def accept(self, typ, N0, c): return N0 in c
    def finish(self):
        self.close_eps()
        self.rev = collections.defaultdict(lambda: collections.defaultdict(set))  # tok -> N' -> set of N
        self.toks = set()
        for N, ps in self.prods.items():
            for (t, N2) in ps:
                self.rev[t][N2].add(N); self.toks.add(t)
        # reverse subset automaton
        c0 = frozenset(['END'])
        self.c0 = c0
        self.delta = {}     # (tok, c) -> c'
        self.pre = collections.defaultdict(set)   # c' -> set of (tok, c)
        seen = {c0}; q = [c0]
        while q:
            c = q.pop()
            for t in self.toks:
                c2 = frozenset(x for N2 in c for x in self.rev[t].get(N2, ()))
                if not c2: continue
                self.delta[(t, c)] = c2; self.pre[c2].add((t, c))
                if c2 not in seen: seen.add(c2); q.append(c2)
        self.classes = seen
        return self

class Solver:
    def __init__(self, T, G, L=0, J=0, fuel=300000, maxshapes=3000, maxword=1500):
        self.T, self.G, self.L, self.J = T, G, L, J
        self.C = {}; self.deps = collections.defaultdict(set)
        self.fuel, self.maxshapes, self.maxword = fuel, maxshapes, maxword
        self.work = collections.deque(); self.inwork = set(); self.nsteps = 0; self.miss = set(); self.topmiss = set()

    def fold1(self, word, c):
        G = self.G; word = list(word)
        starts = [0]
        for i, x in enumerate(word):
            if x == 0: starts.append(i + 1)
        assert starts[-1] == len(word)
        j = len(starts) - 1
        while j > self.L:
            d = starts[j] - starts[j - 1] - 1
            c2 = G.delta.get((d, c))
            if c2 is None:
                self.miss.add((d, c)); break
            c = c2; j -= 1
        return tuple(word[:starts[j]]), c

    def fold(self, word, c):
        """set of canonical shapes covering word + class c"""
        if len(word) == 0 or word[-1] == 0: return [self.fold1(word, c)]
        return [self.fold1(tuple(word) + (1,) * t + (0,), c1) for (t, c1) in self.G.pre[c]]

    def get(self, key, user):
        self.deps[key].add(user)
        if key not in self.C:
            self.C[key] = set(); self.push(key)
        return self.C[key]
    def push(self, key):
        if key not in self.inwork: self.inwork.add(key); self.work.append(key)

    def run(self, S, cells, h, c, user, left_blank=False, is_target=None):
        T = self.T
        stack = [(S, list(cells), h, c, 0, False, ())]
        while stack:
            S, cells, h, c, n, inside, path = stack.pop(); self.path = path
            while True:
                if h < 0:
                    if not left_blank:
                        yield (S, tuple(cells), c); break
                    cells.insert(0, 0); h = 0
                if h == len(cells):
                    if left_blank: inside = True
                    i0 = len(cells); z = 0
                    while z < self.J:
                        if i0 == 0:
                            if left_blank: cells.insert(0, 0); h += 1; i0 = 1
                            else: break
                        i0 -= 1
                        if cells[i0] == 0: z += 1
                    shapes = self.get((S, tuple(cells[i0:]), c), user)
                    if i0 == 0 and not left_blank and self.J:
                        for sh in shapes: yield sh
                        break
                    for (S2, w, c2) in shapes:
                        stack.append((S2, cells[:i0] + list(w), i0 - 1, c2, n + 1, inside, path + ((fmt_cells(cells[:i0]), S, fmt_cells(cells[i0:]), c, S2, fmt_cells(w), c2),)))
                    break
                tr = T[(S, cells[h])]
                if tr is None: raise Fail(('halt', user, S, fmt_cells(cells), h, c))
                w, d, S2 = tr
                cells[h] = w; h += d; S = S2; n += 1; self.nsteps += 1
                if n > self.fuel: raise Fail(('fuel', user, S, fmt_cells(cells[:200]), h, c))
                if len(cells) > self.maxword: raise Fail(('long', user, S, fmt_cells(cells[:200]), h, c))
                if left_blank:
                    lo = next((i for i, x in enumerate(cells) if x), len(cells))
                    if h >= lo: inside = True
                    elif inside and d < 0:
                        if lo == len(cells): raise Fail(('noone', user, S, tuple(cells), h, c))
                        ev = (S, lo - h - 1, tuple(cells[lo:]), c)
                        if is_target is None or is_target(ev):
                            yield ev; break
                        inside = False

    def eval_contract(self, key):
        S, ctx, c = key; res = set()
        for (t, c1) in self.G.pre[c]:
            for (S2, cs, c2) in self.run(S, list(ctx) + [1] * t + [0], len(ctx), c1, key):
                for (w, c3) in self.fold(cs, c2): res.add((S2, w, c3))
                if len(res) > self.maxshapes: raise Fail(('shapes', key, sorted(res, key=str)[:10]))
        return res

    def solve(self):
        while self.work:
            key = self.work.popleft(); self.inwork.discard(key)
            res = self.eval_contract(key)
            if res != self.C[key]:
                assert res >= self.C[key], 'non-monotone'
                self.C[key] = res
                for u in self.deps[key]:
                    if u[0] != 'top': self.push(u)

    def top(self, types):
        """types: dict (state,gap,firsttok) -> start nonterminal.  From every class containing the start nonterminal
        of a type, run to the next end turn of a known type and check membership."""
        G = self.G; bad = []; n = 0
        def typ(ev):
            S, gap, cs, c = ev
            d = 0
            for x in cs:
                if x: d += 1
                else: break
            else: return None
            return (S, gap, d)
        is_target = lambda ev: typ(ev) in types
        for (st, gap, d0), N0 in sorted(types.items()):
            for c in sorted(G.classes, key=lambda c: sorted(map(str, c))):
                if not G.accept((st, gap, d0), N0, c): continue
                key = ('top', st, gap, c)
                while True:
                    self.solve()
                    snap = sum(len(v) for v in self.C.values())
                    outs = list(self.run(st, [0] * (gap + 1), gap, c, key, left_blank=True, is_target=is_target))
                    self.solve()
                    if snap == sum(len(v) for v in self.C.values()): break
                for ev in outs:
                    n += 1
                    S2, gap2, cs, c2 = ev
                    ok = True
                    for (w, c3) in self.fold(cs, c2):
                        w2, c4 = Solver.fold1(self, w, c3) if self.L == 0 else self.fullfold(w, c3)
                        if len(w2) or not G.accept(typ(ev), types[typ(ev)], c4):
                            ok = False; self.topmiss.add((typ(ev), w2, c4))
                    if not ok: bad.append(((st, gap, sorted(map(str, c))), (S2, gap2, fmt_cells(cs), sorted(map(str, c2)))))
        return n, bad
    def fullfold(self, w, c):
        L = self.L; self.L = 0
        try: return self.fold1(w, c)
        finally: self.L = L

def gram_m0():
    """Gram of cryptids PR 42 for 1RB0RC_1LC0RB_1LD0LD_1RA1LE_---0LF_1LB1LF, with a leading 1 for our phase."""
    G = NFA(); a = G.add
    a('Top', [1], 'ValidR')
    a('ValidR', [4], 'Post41'); a('ValidR', [4, 1], 'Post41')
    a('Post41', [3, 5, 1, 1], 'END'); a('Post41', [], 'Post41Out')
    a('Post41Out', [3, 6, 5, 1, 1], 'END')
    for t in ([3], [5]): a('Post41Out', t, 'Body2Tail')
    for t in ([6], [8], [2, 5], [2, 1, 3], [4, 1, 3]): a('Post41Out', t, 'RareTail')
    a('RareTail', [6], 'RareTail'); a('RareTail', [8], 'RareTail'); a('RareTail', [], 'ValidR')
    a('Body2Tail', [6], 'Body2Tail'); a('Body2Tail', [8], 'Body2Tail')
    a('Body2Tail', [], 'RareTail')
    for t in ([9], [11], [5, 5], [5, 1, 3], [7, 1, 3]): a('Body2Tail', t, 'RareTail')
    a('Body2Tail', [6, 6, 5, 1, 1], 'END')
    return G.finish()

def report(Sv, n, bad, v=False):
    C = Sv.C
    print('classes', len(Sv.G.classes), 'contracts', len(C), 'shapes', sum(len(x) for x in C.values()),
          'max', max(len(x) for x in C.values()), 'top outcomes', n, 'bad', len(bad), 'steps', Sv.nsteps)
    for b in bad[:10]: print('  BAD', b)
    if v:
        for (S, ctx, c), sh in sorted(C.items(), key=str):
            print(chr(65 + S), fmt_cells(ctx), sorted(map(str, c)), '->', len(sh))
            for (S2, w, c2) in sorted(sh, key=str)[:12]: print('     ', chr(65 + S2), fmt_cells(w), '+', sorted(c2))
    if not bad: print('CLOSED')

if __name__ == '__main__':
    T = parse_tm('1RB0RC_1LC0RB_1LD0LD_1RA1LE_---0LF_1LB1LF')
    G = gram_m0()
    # check samples are in the grammar
    nin = tot = 0
    for ln in open('m0.txt'):
        a, b = ln.split(':'); toks = [int(x) for x in b.split()]
        if a.split()[1:] != ['F', '0'] or toks[0] != 1: continue
        c = G.c0
        for t in reversed(toks):
            c = G.delta.get((t, c))
            if c is None: break
        tot += 1; nin += (c is not None and 'Top' in c)
    print('samples in grammar', nin, 'of', tot)
    L = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    J = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    Sv = Solver(T, G, L=L, J=J)
    try:
        n, bad = Sv.top({(5, 0, 1): 'Top'})
        report(Sv, n, bad, '-v' in sys.argv)
    except Fail as e:
        print('FAIL', e.args[0]); print('contracts', len(Sv.C), 'shapes', sum(len(x) for x in Sv.C.values()))
