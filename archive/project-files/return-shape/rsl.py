#!/usr/bin/env python3
"""Return-shape learner (prototype).
Tape right of a cut = token list, token d = 1^d 0.  Tail classes N_p = tails whose first k tokens are p and whose
(k+1)-grams are all allowed (a k-th order Markov grammar learnt from end-turn samples).
Contract C(S,p) = finite set of (S', word, q): state S entering a tail in N_p at its first cell leaves it to the left
in state S' with the tail rewritten to word + N_q.  Least fixpoint; soundness is by strong induction on step budget
(a call that never returns is fine).  Halting transition reachable symbolically = failure."""
import sys, collections, itertools

class Fail(Exception): pass

def parse_tm(s, mirror=False):
    T = {}
    for i, row in enumerate(s.split('_')):
        for b in range(2):
            t = row[3*b:3*b+3]
            if t[0] == '-': T[(i, b)] = None
            else:
                d = 1 if t[1] == 'R' else -1
                T[(i, b)] = (int(t[0]), -d if mirror else d, ord(t[2]) - 65)
    return T

def load_samples(fn, maxn=None, skip=0):
    out = []
    for ln in open(fn):
        if ln.startswith('HALT'): continue
        a, b = ln.split(':')
        step, st, gap = a.split()
        toks = tuple(int(x) for x in b.split())
        out.append((ord(st) - 65, int(gap), toks))
    out = out[skip:]
    if maxn: out = out[:maxn]
    return out

class Grammar:
    def __init__(self, k, samples):
        self.k = k
        self.grams = set()          # allowed (k+1)-grams (padded with zeros at the end)
        self.starts = collections.defaultdict(set)   # (state,gap) -> set of start windows
        for st, gap, toks in samples:
            t = toks + (0,) * (k + 1)
            self.starts[(st, gap)].add(t[:k])
            for i in range(len(t) - k):
                self.grams.add(t[i:i + k + 1])
        self.succ = collections.defaultdict(list)
        for g in sorted(self.grams):
            self.succ[g[:k]].append(g[1:])
        self.blank = (0,) * k
    def ok(self, p, q): return p + (q[-1],) in self.grams and p[1:] == q[:-1]

class Learner:
    def __init__(self, T, G, L=0, fuel=200000, maxshapes=400, maxword=600, verbose=False):
        self.T, self.G, self.L = T, G, L
        self.C = {}                  # (S,p) -> set of shapes
        self.deps = collections.defaultdict(set)
        self.fuel, self.maxshapes, self.maxword = fuel, maxshapes, maxword
        self.verbose = verbose
        self.work = collections.deque()
        self.inwork = set()
        self.nsteps = 0

    def fold(self, word, q):
        """canonical (word,q): fold complete trailing tokens of word into the class when the gram is allowed,
        keeping at least L leading tokens explicit."""
        G = self.G; word = list(word)
        # token starts in word
        starts = [0]
        for i, c in enumerate(word):
            if c == 0: starts.append(i + 1)
        # complete tokens are word[starts[j]:starts[j+1]]; trailing partial (ones) blocks folding
        if starts[-1] != len(word): return tuple(word), q
        ntok = len(starts) - 1
        j = ntok
        while j > self.L:
            d = starts[j] - starts[j - 1] - 1
            p = (d,) + q[:-1]
            if p + (q[-1],) in G.grams:
                q = p; j -= 1
            else: break
        return tuple(word[:starts[j]]), q

    def get(self, key, user):
        self.deps[key].add(user)
        if key not in self.C:
            self.C[key] = set()
            self.push(key)
        return self.C[key]
    def push(self, key):
        if key not in self.inwork:
            self.inwork.add(key); self.work.append(key)

    def run(self, S, cells, h, q, user, left_blank=False, on_event=None):
        """DFS over symbolic executions. Yields results: for frame mode (S', cells, q) at exit left.
        For left_blank mode yields at first end-turn event (S', gap, cells_from_lo, q)."""
        T = self.T
        stack = [(S, list(cells), h, q, 0, False)]
        while stack:
            S, cells, h, q, n, inside = stack.pop()
            while True:
                if h < 0:
                    if not left_blank:
                        yield (S, tuple(cells), q); break
                    cells.insert(0, 0); h = 0
                if h == len(cells):
                    if left_blank: inside = True
                    shapes = self.get((S, q), user)
                    base = cells
                    for (S2, w, q2) in shapes:
                        stack.append((S2, base + list(w), len(base) - 1, q2, n + 1, inside))
                    break
                b = cells[h]
                tr = T[(S, b)]
                if tr is None:
                    raise Fail(('halt', user, S, tuple(cells), h, q))
                w, d, S2 = tr
                cells[h] = w; h += d; S = S2; n += 1; self.nsteps += 1
                if n > self.fuel: raise Fail(('fuel', user, S, tuple(cells[:80]), h, q))
                if len(cells) > self.maxword: raise Fail(('long', user, S, tuple(cells[:80]), h, q))
                if left_blank:
                    lo = next((i for i, c in enumerate(cells) if c), None)
                    if lo is None: lo = len(cells)   # leftmost one is in the tail (assumed)
                    if h >= lo: inside = True
                    elif inside and d < 0:
                        if lo == len(cells): raise Fail(('noone', user, S, tuple(cells), h, q))
                        yield (S, lo - h - 1, tuple(cells[lo:]), q); break

    def eval_contract(self, key):
        S, p = key
        G = self.G
        res = set()
        for q in G.succ[p]:
            cells = [1] * p[0] + [0]
            for (S2, cs, q2) in self.run(S, cells, 0, q, key):
                res.add((S2,) + self.fold(cs, q2))
                if len(res) > self.maxshapes: raise Fail(('shapes', key))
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

    def top(self):
        """outer cycle: from each turn type and start window, to the next end turn; check membership."""
        G = self.G; bad = []; n = 0
        for (st, gap), wins in sorted(G.starts.items()):
            for p in sorted(wins):
                key = ('top', st, gap, p)
                while True:
                    self.solve()
                    snapshot = {k: len(v) for k, v in self.C.items()}
                    outs = list(self.run(st, [0] * (gap + 1), gap, p, key, left_blank=True))
                    self.solve()
                    if snapshot == {k: len(v) for k, v in self.C.items()}: break
                for (S2, gap2, cs, q2) in outs:
                    n += 1
                    why = self.member(S2, gap2, cs, q2)
                    if why: bad.append(((st, gap, p), (S2, gap2, cs, q2), why))
        return n, bad

    def member(self, S2, gap2, cs, q):
        G = self.G
        if (S2, gap2) not in G.starts: return 'turn type'
        w, q2 = cs, q
        # tokenise cs fully
        if len(cs) and cs[-1] != 0:
            return 'ends in 1'
        toks = []; d = 0
        for c in cs:
            if c: d += 1
            else: toks.append(d); d = 0
        for d in reversed(toks):
            p = (d,) + q2[:-1]
            if p + (q2[-1],) not in G.grams: return 'gram %s' % (p + (q2[-1],),)
            q2 = p
        if q2 not in G.starts[(S2, gap2)]: return 'start window %s' % (q2,)
        return None

def fmt_cells(cs):
    out = []; d = 0
    for c in cs:
        if c: d += 1
        else: out.append(str(d)); d = 0
    s = ' '.join(out)
    if d: s += ' 1^%d|' % d
    return s

if __name__ == '__main__':
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('tm'); ap.add_argument('samples')
    ap.add_argument('-k', type=int, default=2); ap.add_argument('-L', type=int, default=0)
    ap.add_argument('--mirror', action='store_true')
    ap.add_argument('--skip', type=int, default=0); ap.add_argument('--maxn', type=int, default=None)
    ap.add_argument('-v', action='store_true')
    a = ap.parse_args()
    T = parse_tm(a.tm, a.mirror)
    sm = load_samples(a.samples, a.maxn, a.skip)
    G = Grammar(a.k, sm)
    print('samples', len(sm), 'k', a.k, 'grams', len(G.grams), 'windows', len(G.succ), 'turn types',
          {(chr(65 + s), g): len(w) for (s, g), w in G.starts.items()})
    Lr = Learner(T, G, L=a.L, verbose=a.v)
    try:
        n, bad = Lr.top()
    except Fail as e:
        print('FAIL', e.args[0][0], e.args[0][1:])
        print('contracts so far', len(Lr.C), 'shapes', sum(len(v) for v in Lr.C.values()))
        sys.exit(1)
    print('contracts', len(Lr.C), 'shapes', sum(len(v) for v in Lr.C.values()), 'max', max(len(v) for v in Lr.C.values()),
          'top outcomes', n, 'bad', len(bad), 'steps', Lr.nsteps)
    for b in bad[:15]: print('  BAD', b[0], '->', chr(65 + b[1][0]), b[1][1], fmt_cells(b[1][2]), b[1][3], b[2])
    if a.v:
        for (S, p), v in sorted(Lr.C.items()):
            print(chr(65 + S), p, '->', len(v))
            for (S2, w, q) in sorted(v): print('     ', chr(65 + S2), fmt_cells(w), '+', q)
    if not bad: print('CLOSED')
