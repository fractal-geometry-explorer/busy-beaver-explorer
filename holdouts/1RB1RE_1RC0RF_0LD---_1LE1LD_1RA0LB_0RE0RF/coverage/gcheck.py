"""Exact closure check of a candidate invariant for table W at PR 93's macro level (PR 93's frame).
Invariant: for each mode m in R/L/J, configurations Cfg_m(l, r) with l in GL[m], r in GR[m] (outward words, then 0^inf).
Checks: (1) coverage: every (l, r) in GL[m] x GR[m] matches the LHS of some rule of mode m;
        (2) closure: each rule maps GL[m0] x GR[m0] (where it matches) into GL[m1] x GR[m1] (sides checked separately,
            for every value class of the rule's counts).
Rules: pr93rules.RULES (proved in lean/PR93Rules.lean) + extra raw-stretch rules (to be proved)."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'py'))
sys.path.insert(0, os.path.join(HERE, '..', '..', '..', 'tools', 'py', 'pdsexit'))
import sys, itertools, math
from collections import defaultdict, deque
from sidedfa import SideDFA
from macro import RULES as BASE_RULES, rule_vars, inst, pat_regex

class G:
    def __init__(self, rx):
        self.rx = rx; self.D = SideDFA(rx); D = self.D
        self.acc = [D.accept_state in S for S in D.sets]
    def push(self, s, w):
        for c in reversed(w): s = self.D.d[(s, c)]
        return s

def reach_pairs(A, B):
    """reachable (sA, sB) over common inward words from the blanks; with parent pointers for words"""
    st = (A.D.blank, B.D.blank); par = {st: None}; dq = deque([st])
    while dq:
        x = dq.popleft()
        for c in '01':
            y = (A.D.d[(x[0], c)], B.D.d[(x[1], c)])
            if y not in par: par[y] = (x, c); dq.append(y)
    return par

def word_of(par, x):
    w = ''
    while par[x] is not None: x, c = par[x]; w = c + w
    return w[::-1]   # inward word read -> outward word

def period_bound(gs, words):
    P, LCM = 0, 1
    for g in gs:
        n = g.D.n
        for w in words:
            f = tuple(g.push(s, w) for s in range(n)); seq = [tuple(range(n))]; seen = {seq[0]: 0}
            cur = seq[0]
            while True:
                cur = tuple(f[i] for i in cur)  # compose: apply w once more
                if cur in seen: p = seen[cur]; per = len(seq) - p; break
                seen[cur] = len(seq); seq.append(cur)
            P = max(P, p); LCM = LCM * per // math.gcd(LCM, per)
    return P, LCM

class Check:
    def __init__(self, GL, GR, rules):
        self.GL = {m: G(GL[m]) for m in GL}; self.GR = {m: G(GR[m]) for m in GR}
        self.rules = rules
        words = set()
        for r in rules:
            for side in ('L0', 'R0', 'L1', 'R1'):
                for t in r[side][0]:
                    if t[0] == 'r': words.add(t[1])
        self.P, self.per = period_bound(list(self.GL.values()) + list(self.GR.values()), sorted(words))
        self.V = self.P + self.per + 1
    def coverage(self, m):
        rs = [r for r in self.rules if r['m0'] == m and not r.get('nocover')]
        out = []
        for side, g in (('L0', self.GL[m]), ('R0', self.GR[m])):
            mats = [SideDFA(pat_regex(*r[side])) for r in rs]
            D = g.D
            st0 = (D.blank,) + tuple(x.blank for x in mats); par = {st0: None}; dq = deque([st0])
            while dq:
                x = dq.popleft()
                for a in '01':
                    y = (D.d[(x[0], a)],) + tuple(mm.d[(x[i+1], a)] for i, mm in enumerate(mats))
                    if y not in par: par[y] = (x, a); dq.append(y)
            vecs = {}
            for x in par:
                if g.acc[x[0]]:
                    v = tuple(mm.accept_state in mm.sets[x[i+1]] for i, mm in enumerate(mats))
                    if v not in vecs: vecs[v] = word_of(par, x)
            out.append(vecs)
        bad = []
        for a, wa in out[0].items():
            for b, wb in out[1].items():
                if not any(x and y for x, y in zip(a, b)): bad.append((wa, wb))
        return bad, [r['name'] for r in rs]
    def closure(self, r):
        """per side: counterexamples (v, outward word of the rest) where the image leaves the target language"""
        bad = []
        vs = rule_vars(r)
        for side, gs, gt in (('L', self.GL[r['m0']], self.GL[r['m1']]), ('R', self.GR[r['m0']], self.GR[r['m1']])):
            P0, P1 = r[side + '0'], r[side + '1']
            par = reach_pairs(gs, gt)
            for vals in itertools.product(range(self.V), repeat=len(vs)):
                env = dict(zip(vs, vals))
                w0, w1 = inst(P0[0], env), inst(P1[0], env)
                for (a, b) in par:
                    if P0[1] and (a, b) != (gs.D.blank, gt.D.blank): continue
                    if gs.acc[gs.push(a, w0)] and not gt.acc[gt.push(b, w1)]:
                        bad.append((side, env, w0, w1, word_of(par, (a, b)))); break
                if len(bad) > 3: break
        return bad
