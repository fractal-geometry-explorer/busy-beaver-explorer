"""Macro-level closed language for table W in PR 93's frame (W = 1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0LB0LF, halt iff D
reads 0 with a 1 on its left).  Abstract configurations:
   ('M', m, sL, sR): CfgR/CfgL/CfgJ (m = R/L/J) of PR 93 with l, r (outward words) in the languages of DFA states sL, sR
   ('W', q, sL, sR, fresh): a raw configuration, head reading the first cell of r (outward), state q
Macro states step by PR 93's rule schemata (pr93rules.RULES, proved for the machine in lean/PR93Rules.lean); a macro state
that some concrete configuration leaves uncovered also steps raw.  Raw states step by W, with the halt test."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'py'))
sys.path.insert(0, os.path.join(HERE, '..', '..', '..', 'tools', 'py', 'pdsexit'))
import sys, os, itertools, re
from collections import deque, defaultdict
from sidedfa import SideDFA, machine
import pr93rules

W = '1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0LB0LF'
MW = machine(W)

def parse_e(e):
    e = e.replace(' ', ''); v = None; c = 0
    for t in e.split('+'):
        if t.isdigit(): c += int(t)
        else:
            assert v is None and re.fullmatch(r'[a-z]', t), e; v = t
    return (v, c)

def side_pat(side):
    toks, base = side
    out = []
    for t in toks:
        if t[0] == 'c':
            if t[1]: out.append(('c', ''.join(map(str, t[1]))))
        else: out.append(('r', ''.join(map(str, t[1])), parse_e(t[2])))
    return out, (base == '0inf')

RULES = []
for (name, m0, l0, r0, m1, l1, r1) in pr93rules.RULES:
    RULES.append(dict(name=name, m0=m0, m1=m1, L0=side_pat(l0), R0=side_pat(r0), L1=side_pat(l1), R1=side_pat(r1)))

def rule_vars(r):
    vs = set()
    for side in ('L0', 'R0', 'L1', 'R1'):
        for t in r[side][0]:
            if t[0] == 'r' and t[2][0]: vs.add(t[2][0])
    return sorted(vs)

def inst(pat, env):
    s = []
    for t in pat:
        if t[0] == 'c': s.append(t[1])
        else:
            v, c = t[2]; s.append(t[1] * ((env[v] if v else 0) + c))
    return ''.join(s)

def pat_regex(pat, blank):
    s = ''
    for t in pat:
        if t[0] == 'c': s += t[1]
        else:
            v, c = t[2]
            s += t[1] * c + ('(' + t[1] + ')*' if v else '')
    return s + ('' if blank else '(0|1)*')

class Side:
    def __init__(self, rx):
        self.D = SideDFA(rx); D = self.D
        self.n = D.n
        self.pre = defaultdict(lambda: defaultdict(set))  # pre[c][t] = {s: d(s,c)=t}
        for (s, a), t in D.d.items(): self.pre[a][t].add(s)
        self.memo_pop = {}; self.memo_push = {}
    def push_word(self, s, w):  # w outward; the first cell ends nearest the head
        k = (s, w)
        if k in self.memo_push: return self.memo_push[k]
        t = s
        for c in reversed(w): t = self.D.d[(t, c)]
        self.memo_push[k] = t; return t
    def pop_word(self, s, w, blank):
        k = (s, w, blank)
        if k in self.memo_pop: return self.memo_pop[k]
        S = {s}
        for c in w:
            S = set().union(*[self.pre[c][x] for x in S]) if S else set()
            if not S: break
        if blank: S = S & {self.D.blank}
        self.memo_pop[k] = frozenset(S); return self.memo_pop[k]
    def pops(self, s):
        return [(x, c) for c in '01' for x in self.pre[c][s]]

def vectors(side, pats):
    """for each side state, the set of match vectors (tuple of bools) over the patterns [(pat, blank)]"""
    mats = [SideDFA(pat_regex(p, b)) for (p, b) in pats]
    D = side.D
    st0 = (D.blank,) + tuple(m.blank for m in mats)
    seen = {st0}; fr = [st0]
    while fr:
        x = fr.pop()
        for a in '01':
            y = (D.d[(x[0], a)],) + tuple(m.d[(x[i+1], a)] for i, m in enumerate(mats))
            if y not in seen: seen.add(y); fr.append(y)
    out = defaultdict(set)
    for x in seen:
        out[x[0]].add(tuple(m.accept_state in m.sets[x[i+1]] for i, m in enumerate(mats)))
    return out

class Checker:
    def __init__(self, lrx, rrx, V=24, exclude_cover=('rule_pairR',)):
        self.L, self.R = Side(lrx), Side(rrx); self.V = V
        self.cov = {}
        for m in 'RLJ':
            rs = [r for r in RULES if r['m0'] == m and r['name'] not in exclude_cover]
            vl = vectors(self.L, [r['L0'] for r in rs]); vr = vectors(self.R, [r['R0'] for r in rs])
            self.cov[m] = (rs, vl, vr)
        self.ucache = {}
    def covered(self, m, sl, sr):
        rs, vl, vr = self.cov[m]
        for a in vl[sl]:
            for b in vr[sr]:
                if not any(x and y for x, y in zip(a, b)): return False, (a, b)
        return True, None
    def macro_succ(self, m, sl, sr):
        out = []
        for r in RULES:
            if r['m0'] != m: continue
            vs = rule_vars(r)
            for vals in itertools.product(range(self.V), repeat=len(vs)):
                env = dict(zip(vs, vals))
                A = self.L.pop_word(sl, inst(r['L0'][0], env), r['L0'][1])
                if not A: continue
                B = self.R.pop_word(sr, inst(r['R0'][0], env), r['R0'][1])
                if not B: continue
                wl, wr = inst(r['L1'][0], env), inst(r['R1'][0], env)
                for a in A:
                    for b in B:
                        out.append((('M', r['m1'], self.L.push_word(a, wl), self.R.push_word(b, wr)), r['name']))
        return out
    def to_raw(self, m, sl, sr):
        L, R = self.L, self.R
        if m == 'R': return [('W', 'A', sl, R.push_word(sr, '0100'), True)]
        tail = '1' if m == 'L' else '100'
        q = 'B' if m == 'L' else 'C'
        return [('W', q, a, R.push_word(sr, c + tail), True) for (a, c) in L.pops(sl)]
    def raw_succ(self, q, sl, sr, fresh):
        """returns (successors, halts)"""
        L, R = self.L, self.R
        out = []; halts = []
        pat = {'A': ('0100', 'R'), 'B': (None, 'L'), 'C': (None, 'J')}
        if not fresh and q in pat:
            # split by the first cells: matching part -> macro, the rest -> raw (cells pushed back)
            need = '0100' if q == 'A' else None
            if q == 'A':
                rest = []
                # enumerate the first 4 cells
                br = [(sr, '')]
                for _ in range(4):
                    br = [(x, cs + c) for (s, cs) in br for (x, c) in R.pops(s)]
                parts = defaultdict(set)
                for (x, cs) in br:
                    if cs == '0100': out.append((('M', 'R', sl, x), 'recog'))
                    else: parts[cs].add(x)
                states = [(R.push_word(x, cs)) for cs, xs in parts.items() for x in xs]
            else:
                tail = '1' if q == 'B' else '100'
                k = 1 + len(tail)
                br = [(sr, '')]
                for _ in range(k):
                    br = [(x, cs + c) for (s, cs) in br for (x, c) in R.pops(s)]
                parts = defaultdict(set)
                for (x, cs) in br:
                    if cs[1:] == tail: out.append((('M', 'L' if q == 'B' else 'J', L.push_word(sl, cs[0]), x), 'recog'))
                    else: parts[cs].add(x)
                states = [R.push_word(x, cs) for cs, xs in parts.items() for x in xs]
            srs = set(states)
        else:
            srs = {sr}
        for s in srs:
            for (x, b) in R.pops(s):
                if q == 'D' and b == '0' and any(c == '1' for (_, c) in L.pops(sl)):
                    halts.append(('W', q, sl, s))
                w, d, q2 = MW[(q, b)]
                if d == 'R': out.append((('W', q2, L.push_word(sl, w), x, False), 'raw'))
                else:
                    x2 = R.push_word(x, w)
                    for (a, c) in L.pops(sl): out.append((('W', q2, a, R.push_word(x2, c), False), 'raw'))
        return out, halts
    def run(self, q0='C', maxn=2000000, verbose=True):
        start = ('W', q0, self.L.D.blank, self.R.D.blank, False)
        par = {start: None}; dq = deque([start]); halts = []; unc = []
        while dq:
            c = dq.popleft()
            if c[0] == 'M':
                _, m, sl, sr = c
                ok, why = self.covered(m, sl, sr)
                succ = self.macro_succ(m, sl, sr)
                if not ok:
                    unc.append((c, why))
                    succ += [(x, 'toraw') for x in self.to_raw(m, sl, sr)]
            else:
                succ, h = self.raw_succ(*c[1:])
                if h:
                    halts.append((c, h)); break
            for (n, how) in succ:
                if n not in par:
                    par[n] = (c, how); dq.append(n)
            if len(par) > maxn: return par, halts, unc, 'cap'
        return par, halts, unc, ('halt' if halts else 'closed')

def path(par, c):
    out = []
    while c is not None:
        p = par[c]; out.append((c, p[1] if p else 'start')); c = p[0] if p else None
    return out[::-1]

# ---------- concrete witnesses (diagnostics only) ----------
def c_pop(s, w, blank):
    s2 = s + '0' * (len(w) + 2)
    if not s2.startswith(w): return None
    rest = s[len(w):] if len(s) >= len(w) else ''
    if blank and '1' in rest: return None
    return rest
def strip0(s): return s.rstrip('0')
def c_macro(m, l, r, VMAX=80):
    out = []
    for rl in RULES:
        if rl['m0'] != m: continue
        vs = rule_vars(rl)
        rng = range(VMAX if len(vs) < 2 else 30)
        for vals in itertools.product(rng, repeat=len(vs)):
            env = dict(zip(vs, vals))
            a = c_pop(l, inst(rl['L0'][0], env), rl['L0'][1])
            if a is None: continue
            b = c_pop(r, inst(rl['R0'][0], env), rl['R0'][1])
            if b is None: continue
            out.append((rl['name'], ('M', rl['m1'], strip0(inst(rl['L1'][0], env) + a), strip0(inst(rl['R1'][0], env) + b))))
            break
    return out
def c_raw(q, l, r):
    b = (r + '0')[0]; r1 = r[1:]
    w, d, q2 = MW[(q, b)]
    halt = (q == 'D' and b == '0' and (l + '0')[0] == '1')
    if d == 'R': return ('W', q2, strip0(w + l), strip0(r1)), halt
    c = (l + '0')[0]; return ('W', q2, strip0(l[1:]), strip0(c + w + r1)), halt
def c_recog(q, l, r):
    if q == 'A' and (r + '0000')[:4] == '0100': return ('M', 'R', l, strip0(r[4:]))
    if q == 'B' and (r + '00')[1:2] == '1': return ('M', 'L', strip0((r + '0')[0] + l), strip0(r[2:]))
    if q == 'C' and (r + '0000')[1:4] == '100': return ('M', 'J', strip0((r + '0')[0] + l), strip0(r[4:]))
    return None
