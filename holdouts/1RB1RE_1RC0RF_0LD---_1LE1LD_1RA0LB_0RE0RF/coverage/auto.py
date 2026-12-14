"""Inward DFAs for tape sides: words are outward cell strings followed by 0^inf; a DFA reads the side inward (far end
first), from init, with delta(init,'0') = init.  A language here is always closed under far zeros."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'py'))
sys.path.insert(0, os.path.join(HERE, '..', '..', '..', 'tools', 'py', 'pdsexit'))
from collections import defaultdict, deque
import itertools

class DFA:
    def __init__(self, n, init, d, acc):
        self.n, self.init, self.d, self.acc = n, init, d, frozenset(acc)   # d[(s,c)] -> t
    @staticmethod
    def from_words_nfa(nfa_init, nfa_tr, nfa_eps, nfa_acc):
        """subset construction of an inward NFA (dicts); init closure must be 0-closed by construction of caller"""
        def cl(S):
            S = set(S); fr = list(S)
            while fr:
                x = fr.pop()
                for y in nfa_eps.get(x, ()):
                    if y not in S: S.add(y); fr.append(y)
            return frozenset(S)
        I = cl(nfa_init)
        # make init 0-closed: iterate union with 0-successors (sound: language is closed under far zeros)
        while True:
            J = cl(I | {y for x in I for (c, y) in nfa_tr.get(x, ()) if c == '0'})
            if J == I: break
            I = J
        ids = {I: 0}; sets = [I]; fr = [I]; d = {}
        while fr:
            S = fr.pop()
            for c in '01':
                T = cl({y for x in S for (cc, y) in nfa_tr.get(x, ()) if cc == c})
                if T not in ids: ids[T] = len(sets); sets.append(T); fr.append(T)
                d[(ids[S], c)] = ids[T]
        acc = {i for i, S in enumerate(sets) if S & nfa_acc}
        return DFA(len(sets), 0, d, acc).minimize()
    def minimize(self):
        # reachable
        reach = {self.init}; fr = [self.init]
        while fr:
            s = fr.pop()
            for c in '01':
                t = self.d[(s, c)]
                if t not in reach: reach.add(t); fr.append(t)
        states = sorted(reach)
        part = {s: (s in self.acc) for s in states}
        while True:
            sig = {s: (part[s], part[self.d[(s, '0')]], part[self.d[(s, '1')]]) for s in states}
            keys = {}; newp = {}
            for s in states:
                k = sig[s]
                if k not in keys: keys[k] = len(keys)
                newp[s] = keys[k]
            if len(set(newp.values())) == len(set(part.values())):
                part = newp; break
            part = newp
        # renumber with init = 0
        order = {}; q = [part[self.init]]; order[part[self.init]] = 0
        rep = {}
        for s in states: rep.setdefault(part[s], s)
        fr = deque([part[self.init]])
        while fr:
            b = fr.popleft()
            for c in '01':
                b2 = part[self.d[(rep[b], c)]]
                if b2 not in order: order[b2] = len(order); fr.append(b2)
        d = {}
        for b, s in rep.items():
            for c in '01': d[(order[b], c)] = order[part[self.d[(s, c)]]]
        acc = {order[part[s]] for s in states if s in self.acc}
        return DFA(len(order), 0, d, acc)
    def push(self, s, w):
        for c in reversed(w): s = self.d[(s, c)]
        return s
    def accepts(self, w): return self.push(self.init, w) in self.acc
    def empty(self): return not self.acc
    def key(self):
        return (self.n, tuple(sorted(self.d.items())), tuple(sorted(self.acc)))

def union(A, B):
    if A is None: return B
    if B is None: return A
    st = {(A.init, B.init): 0}; fr = [(A.init, B.init)]; d = {}; acc = set()
    while fr:
        x = fr.pop(); i = st[x]
        if x[0] in A.acc or x[1] in B.acc: acc.add(i)
        for c in '01':
            y = (A.d[(x[0], c)], B.d[(x[1], c)])
            if y not in st: st[y] = len(st); fr.append(y)
            d[(i, c)] = st[y]
    return DFA(len(st), 0, d, acc).minimize()

def subset_of(A, B):
    """L(A) <= L(B)?  returns (True, None) or (False, witness outward word)"""
    st = {(A.init, B.init): None}; fr = deque([(A.init, B.init)])
    while fr:
        x = fr.popleft()
        if x[0] in A.acc and x[1] not in B.acc:
            w = ''; y = x
            while st[y] is not None: y, c = st[y]; w += c
            return False, w  # inward letters reversed back = outward
        for c in '01':
            y = (A.d[(x[0], c)], B.d[(x[1], c)])
            if y not in st: st[y] = (x, c); fr.append(y)
    return True, None

# ---- patterns: list of tokens ('c', bits) | ('r', bits, (var, const)) ; a 'class' gives each var either an exact
#      value ('=', v) or a residue class ('>=', P, per, c) meaning v >= P, v = c mod per
def pattern_nfa(pat, env, base):
    """inward NFA (states ints) of the outward words of the pattern; returns (init, tr, eps, acc).
    Reading inward = reading the outward word reversed."""
    tr = defaultdict(set); eps = defaultdict(set); cnt = itertools.count()
    start = next(cnt); cur = start
    def lit(bits, cur):
        for c in bits:
            n = next(cnt); tr[cur].add((c, n)); cur = n
        return cur
    for t in reversed(pat):  # reversed token order, each token's bits reversed
        if t[0] == 'c': cur = lit(t[1][::-1], cur); continue
        bits = t[1][::-1]; v, c0 = t[2]
        spec = env.get(v) if v else ('=', 0)
        if spec[0] == '=':
            cur = lit(bits * (spec[1] + c0), cur)
        else:
            _, P, per, c = spec
            # count = v + c0 with v >= P, v = c mod per : smallest v0 >= P with v0 = c (mod per)
            v0 = P + ((c - P) % per)
            cur = lit(bits * (v0 + c0), cur)
            loop_start = cur
            # (bits^per)*
            if per > 0:
                x = cur
                for _ in range(per):
                    x = lit(bits, x)
                eps[x].add(loop_start)
                end = next(cnt); eps[loop_start].add(end); cur = end
    return start, tr, eps, {cur}

def pop_states(A, pat, env, base):
    """{s : exists q in pattern: A reads q (inward, after the rest) from s into acc}; base: rest blank (s = init only)"""
    st0, tr, eps, acc = pattern_nfa(pat, env, base)
    # backward reachability in the product (s, nfa) from (acc_A, acc_nfa)
    def cl(S):
        S = set(S); fr = list(S)
        while fr:
            x = fr.pop()
            for y in eps.get(x, ()):
                if y not in S: S.add(y); fr.append(y)
        return S
    res = set()
    cand = [A.init] if base else range(A.n)
    for s in cand:
        S = {(s, x) for x in cl({st0})}; fr = list(S); ok = False
        while fr:
            (a, x) = fr.pop()
            if x in acc and a in A.acc: ok = True; break
            for (c, y) in tr.get(x, ()):
                for y2 in cl({y}):
                    z = (A.d[(a, c)], y2)
                    if z not in S: S.add(z); fr.append(z)
        if ok: res.add(s)
    return res

def image(A, pops, pat, env):
    """language { p . u : u reads A into pops, p in pattern } as a DFA"""
    st0, tr, eps, acc = pattern_nfa(pat, env, False)
    # NFA: A's states as ('a', s); pattern states ('p', x)
    ntr = defaultdict(set); neps = defaultdict(set)
    for (s, c), t in A.d.items(): ntr[('a', s)].add((c, ('a', t)))
    for x, es in tr.items():
        for (c, y) in es: ntr[('p', x)].add((c, ('p', y)))
    for x, ys in eps.items():
        for y in ys: neps[('p', x)].add(('p', y))
    for s in pops: neps[('a', s)].add(('p', st0))
    return DFA.from_words_nfa({('a', A.init)}, ntr, neps, {('p', x) for x in acc})

def from_regex(rx):
    import sys
    from sidedfa import SideDFA
    S = SideDFA(rx)
    return DFA(S.n, S.blank, dict(S.d), {i for i, T in enumerate(S.sets) if S.accept_state in T}).minimize()

def from_words(words):
    rx = '|'.join('(' + w + ')' for w in words) if words else None
    return from_regex(rx) if rx else None

def widen(A, k):
    """quotient by k-round Moore equivalence (= equal accepted words of length <= k), determinized and minimized"""
    if A is None: return None
    part = {s: int(s in A.acc) for s in range(A.n)}
    for _ in range(k):
        sig = {s: (part[s], part[A.d[(s, '0')]], part[A.d[(s, '1')]]) for s in range(A.n)}
        ids = {}; newp = {}
        for s in range(A.n):
            if sig[s] not in ids: ids[sig[s]] = len(ids)
            newp[s] = ids[sig[s]]
        if len(ids) == len(set(part.values())): part = newp; break
        part = newp
    tr = defaultdict(set)
    for (s, c), t in A.d.items(): tr[part[s]].add((c, part[t]))
    return DFA.from_words_nfa({part[A.init]}, tr, {}, {part[s] for s in A.acc})
