"""Closed tape language with DFAs built from regexes (PR 93 frame of table W).
Side = outward cells then 0^inf; DFA reads inward from the blank far end (subset construction of the reversed NFA)."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'py'))
sys.path.insert(0, os.path.join(HERE, '..', '..', '..', 'tools', 'py', 'pdsexit'))
import sys
import regex
from collections import deque, defaultdict

class SideDFA:
    def __init__(self, rx):
        nfa, s, f = regex.parse('(' + rx + ')0*')
        rt = defaultdict(set); re_ = defaultdict(set)
        for x, ys in nfa.eps.items():
            for y in ys: re_[y].add(x)
        for x, es in nfa.tr.items():
            for (a, y) in es: rt[y].add((a, x))
        def close(S):
            S = set(S); fr = list(S)
            while fr:
                x = fr.pop()
                for y in re_.get(x, ()):
                    if y not in S: S.add(y); fr.append(y)
            return frozenset(S)
        def step(S, a): return close({y for x in S for (b, y) in rt.get(x, ()) if b == a})
        self.accept_state = s
        cur = close({f}); seen = []
        while cur not in seen:
            seen.append(cur); cur = step(cur, '0')
        cyc = seen[seen.index(cur):]
        assert len(cyc) == 1, ('blank period', len(cyc))
        ids = {cur: 0}; self.sets = [cur]; fr = [cur]; self.d = {}
        while fr:
            S = fr.pop()
            for a in '01':
                T = step(S, a)
                if T not in ids: ids[T] = len(self.sets); self.sets.append(T); fr.append(T)
                self.d[(ids[S], a)] = ids[T]
        self.n = len(self.sets)
        self.blank = 0
        self.pred = defaultdict(list)
        for (i, a), j in self.d.items(): self.pred[j].append((i, a))
        self.sink = ids.get(frozenset())
        self.ok = [s in S for S in self.sets]  # the inward word read is a full word of the language (accepting)
    def push(self, st, a): return self.d[(st, a)]
    def pops(self, st): return self.pred[st]

ST = 'ABCDEF'
def machine(tm):
    R = {}
    for i, p in enumerate(tm.split('_')):
        for b in range(2):
            t = p[3*b:3*b+3]
            if t[2] != '-': R[(ST[i], str(b))] = (t[0], t[1], t[2])
    return R

def bfs(tm, q0, L, Rd, maxn=10**7, halt_test=None):
    M = machine(tm)
    start = (q0, L.blank, Rd.blank)
    par = {start: None}; dq = deque([start]); bad = []
    while dq:
        c = dq.popleft(); q, sl, sr = c
        for (sr2, b) in Rd.pops(sr):
            if halt_test and halt_test(q, b, sl, L): bad.append((c, b)); 
            if (q, b) not in M: bad.append((c, b, 'halt')); continue
            w, d, q2 = M[(q, b)]
            if d == 'R':
                nxt = [(q2, L.push(sl, w), sr2)]
            else:
                sr3 = Rd.push(sr2, w)
                nxt = [(q2, sl2, Rd.push(sr3, cc)) for (sl2, cc) in L.pops(sl)]
            for n in nxt:
                if n not in par:
                    par[n] = (c, b); dq.append(n)
                    if len(par) > maxn: return par, bad, 'cap'
        if bad: return par, bad, 'bad'
    return par, bad, 'closed'

def trace(par, c):
    out = []
    while c is not None:
        out.append(c); p = par[c]; c = p[0] if p else None
    return out[::-1]

def w_halt(q, b, sl, L):
    # W: D reads 0 with a 1 on its left
    return q == 'D' and b == '0' and any(cc == '1' for (_, cc) in L.pops(sl))

if __name__ == '__main__':
    W = '1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0LB0LF'
    lrx, rrx = sys.argv[1], sys.argv[2]
    L, Rd = SideDFA(lrx), SideDFA(rrx)
    print('DFA sizes', L.n, Rd.n, 'sinks', L.sink, Rd.sink)
    par, bad, res = bfs(W, sys.argv[3] if len(sys.argv) > 3 else 'C', L, Rd, halt_test=w_halt)
    print(res, len(par), bad[:3])
    if bad:
        tr = trace(par, bad[0][0])
        print('path length', len(tr))
        for x in tr[-25:]: print('  ', x, 'sinkL' if x[1]==L.sink else '', 'sinkR' if x[2]==Rd.sink else '')

def sample_words(D, maxlen=40):
    """shortest outward word for each DFA state (pushes from blank; outward = reversed push order)"""
    from collections import deque
    best = {D.blank: ''}; dq = deque([D.blank])
    while dq:
        s = dq.popleft()
        if len(best[s]) >= maxlen: continue
        for a in '01':
            t = D.push(s, a)
            if t not in best: best[t] = a + best[s]; dq.append(t)
    return best
