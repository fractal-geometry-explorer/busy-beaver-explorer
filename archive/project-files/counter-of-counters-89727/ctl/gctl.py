"""CTL search, automaton state = (window of K nearest cells, residual set of a tape grammar G for the cells beyond).
Left side: far part read in tape order left->right from 0^inf: forward subset of G.  Right side: far part is a tape
suffix: backward subset (states from which it is accepted).  Empty residual = grammar violation (reported)."""
import sys
from collections import deque, defaultdict
sys.path.insert(0, '/home/user/busy-beaver-explorer/tools/py')
from bbtools.machine import Machine, STATES
H = 2
def canon(w):
    w = list(w)
    for i in range(len(w)-1, 0, -1):
        if w[i] == H and w[i-1] == 0: w[i-1] = H
    return tuple(w)
class Grammar:
    """subclass: init (set, left end state(s) after 0^inf), fin (states accepting 0^inf), delta(q, x) -> set"""
    def fwd(s, S, x): return frozenset(q2 for q in S for q2 in s.delta(q, x))
    def bwd(s, S, x): return frozenset(q for q in s.allstates() if s.delta(q, x) & S)
class Side:
    def __init__(s, G, K, left):
        s.G, s.K, s.left = G, K, left
        s.blankq = ((H,)*K, frozenset(G.init) if left else frozenset(G.fin))
    def push(s, q, x):
        win, R = q
        out = win[s.K-1]
        nw = canon((x,)+win[:s.K-1])
        if out != H:
            R = s.G.fwd(R, out) if s.left else s.G.bwd(R, out)
        if nw == (H,)*s.K and R == s.blankq[1]: return s.blankq
        return (nw, R)
class Auto:
    def __init__(s, side, states):
        s.side = side; s.states = set(states); s.rev = defaultdict(list)
        for q2 in s.states:
            for x in (0, 1):
                q = side.push(q2, x)
                if q in s.states: s.rev[q].append((x, q2))
    def pops(s, q):
        out = list(s.rev[q])
        if q == s.side.blankq: out.append((0, q))
        return out
def chain(side, cells_nearfirst):
    qs = [side.blankq]; q = side.blankq
    for x in reversed(cells_nearfirst):
        q = side.push(q, x); qs.append(q)
    return q, qs
def search(machine, G, K, max_rounds=1000, maxS=3_000_000, verbose=True, stop_on_violation=True, startcfg=None):
    m = Machine.parse(machine)
    SL, SR = Side(G, K, True), Side(G, K, False)
    WL, WR = {SL.blankq}, {SR.blankq}
    if startcfg:
        st0, lc, rc = startcfg
        ql0, qsl = chain(SL, lc); qr0, qsr = chain(SR, rc)
        assert all(q[1] for q in qsl) and all(q[1] for q in qsr), 'start not in grammar'
        WL |= set(qsl); WR |= set(qsr); START = (st0, ql0, qr0)
    else: START = (0, SL.blankq, SR.blankq)
    viol = []
    for rnd in range(max_rounds):
        AL, AR = Auto(SL, WL), Auto(SR, WR)
        start = START; par = {start: None}
        todo = deque([start]); need = set(); halts = []
        def add(n, c):
            if n not in par: par[n] = c; todo.append(n)
        while todo:
            c = todo.popleft(); st, ql, qr = c
            for x, qr2 in AR.pops(qr):
                t = m.table[st][x]
                if t is None: halts.append(c); continue
                w, d, s2 = t
                if d == 1:
                    p = SL.push(ql, w)
                    if not p[1]: viol.append(('L', c, x)); continue
                    if p not in AL.states: need.add(('L', p)); continue
                    add((s2, p, qr2), c)
                else:
                    p1 = SR.push(qr2, w)
                    if not p1[1]: viol.append(('R', c, x)); continue
                    if p1 not in AR.states: need.add(('R', p1)); continue
                    for y, ql2 in AL.pops(ql):
                        p0 = SR.push(p1, y)
                        if not p0[1]: viol.append(('R2', c, x)); continue
                        if p0 not in AR.states: need.add(('R', p0)); continue
                        add((s2, ql2, p0), c)
            if len(par) > maxS: return ('too big', AL, AR, par, halts, viol)
        if verbose: print('round', rnd, len(WL), len(WR), len(par), 'need', len(need), 'halts', len(halts), 'viol', len(viol), flush=True)
        if (halts or viol) and stop_on_violation: return ('halts' if halts else 'viol', AL, AR, par, halts, viol)
        if not need: return ('closed', AL, AR, par, halts, viol)
        for side, p in need: (WL if side == 'L' else WR).add(p)
    return ('rounds', AL, AR, par, halts, viol)
def path(par, c):
    out = []
    while c: out.append(c); c = par[c]
    return out[::-1]
def show(q): return ''.join('01_'[a] for a in q[0]) + '|' + ','.join(sorted(map(str, q[1])))[:60]

def simulate(machine, steps):
    m = Machine.parse(machine); tape = {}; pos = 0; st = 0
    for i in range(steps):
        x = tape.get(pos, 0); t = m.table[st][x]
        if t is None: raise Exception('halt')
        w, d, s2 = t; tape[pos] = w; pos += 1 if d == 1 else -1; st = s2
    lo = min(tape); hi = max(tape)
    left = [tape.get(i, 0) for i in range(pos-1, lo-1, -1)]
    right = [tape.get(i, 0) for i in range(pos, hi+1)]
    while left and left[-1] == 0: left.pop()
    while right and right[-1] == 0: right.pop()
    return st, left, right
