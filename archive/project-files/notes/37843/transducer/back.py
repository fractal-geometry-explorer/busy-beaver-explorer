"""Backward search: D = tapes that can reach a bad tape (a 110/1110 directly before a separator, or a halting round)
in the relaxed run of 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---.  Languages are DFAs over tokens (maximal runs and
the words between them); the round is the crossing-sequence relation of xs.py, so pre(D) is computed exactly (for
the abstract tokens) as an automaton.  If D stops growing and the start tape is not in D, the relaxed run never
reaches a bad tape."""
import sys, os, collections, itertools, time, pickle
import xs
from xs import behaviours, lreg_behaviours, rreg_ok, rreg_halts, isrun, isword, Loop
import comp
from comp import push, tokens
K = xs.K; A1 = xs.A1; B1 = int(os.environ.get('B1', 4))

RUNS = list(range(1, K + 1)) + ['E', 'O']
WORDS = ['w' + '1' * a + '0' * b for a in range(A1 + 1) for b in range(B1 + 1) if a + b] + \
        ['W' + c + '0' * b for c in 'EO' for b in range(B1 + 1)]
SIG = RUNS + WORDS
LB = lreg_behaviours()

# ---------------- DFAs: (n, start, delta: dict (state, sym) -> state, acc: set); symbols SIG + '$' ----------------
# all DFAs here read t1 .. tn '$' (the '^' is implicit); state 0 is the start.
class DFA:
    def __init__(s, delta, acc, n):
        s.delta = delta; s.acc = acc; s.n = n
    def run(s, toks):
        q = 0
        for t in toks:
            q = s.delta.get((q, t))
            if q is None: return False
        return q in s.acc

def minimize(delta, acc, n, syms):
    """complete with a sink, Hopcroft-ish (Moore) minimisation; returns DFA with reachable states renumbered."""
    sink = n; full = {}
    for q in range(n + 1):
        for a in syms: full[(q, a)] = delta.get((q, a), sink) if q < n else sink
    part = [0 if q in acc else 1 for q in range(n + 1)]
    while True:
        sig = {}
        new = []
        for q in range(n + 1):
            k = (part[q],) + tuple(part[full[(q, a)]] for a in syms)
            if k not in sig: sig[k] = len(sig)
            new.append(sig[k])
        if len(set(new)) == len(set(part)): part = new; break
        part = new
    # renumber reachable from 0, drop the dead class (the sink's)
    dead = part[sink]
    m = {}; order = [part[0]]; m[part[0]] = 0; Q = [0]; d2 = {}; acc2 = set()
    rep = {}
    for q in range(n + 1): rep.setdefault(part[q], q)
    i = 0
    while i < len(order):
        c = order[i]; q = rep[c]; i += 1
        if q in acc: acc2.add(m[c])
        for a in syms:
            c2 = part[full[(q, a)]]
            if c2 == dead: continue
            if c2 not in m: m[c2] = len(order); order.append(c2)
            d2[(m[c], a)] = m[c2]
    if part[0] == dead: return DFA({}, set(), 1)
    return DFA(d2, acc2, len(order))

SYMS = SIG + ['$']

def canon():
    """canonical tapes: runs and words alternate; any first token."""
    # states: 0 start, 1 after run, 2 after word, 3 end
    d = {}
    for t in RUNS: d[(0, t)] = 1; d[(2, t)] = 1
    for t in WORDS: d[(0, t)] = 2; d[(1, t)] = 2
    for q in (1, 2): d[(q, '$')] = 3
    return minimize(d, {3}, 4, SYMS)

def bad0():
    """canonical tapes with a bad window: word ending in 11000 or 111000 (or W..000), then run 1, then a word
    starting with 10.  States track the last two tokens."""
    d = {}; states = {(): 0}; acc = set(); Q = [()]
    BW = lambda w: w in ('w11000', 'w111000') or (w[0] == 'W' and w.endswith('000'))
    def nxt(st, t):
        if st == 'BAD': return 'BAD'
        h = st + (t,)
        if len(h) >= 3 and isword(h[-3]) and BW(h[-3]) and h[-2] == 1 and isword(h[-1]) and h[-1][0] == 'w' and h[-1].startswith('w10'): return 'BAD'
        return h[-2:]
    idx = {}
    def sid(st):
        if st not in idx: idx[st] = len(idx); Q.append(st)
        return idx[st]
    sid(()); Q = [()]
    i = 0
    seenq = [()]
    while i < len(seenq):
        st = seenq[i]; i += 1
        for t in SIG:
            s2 = nxt(st, t)
            if s2 not in idx: idx[s2] = len(idx); seenq.append(s2)
            d[(idx[st], t)] = idx[s2]
        e = ('END',) if st != 'BAD' else 'BADEND'
        if e not in idx: idx[e] = len(idx); seenq.append(e) if False else None
        d[(idx[st], '$')] = idx[e]
        if st == 'BAD': acc.add(idx[e])
    D = minimize(d, acc, len(idx), SYMS)
    return product(D, canon(), lambda a, b: a and b)

def product(A, B, op):
    d = {}; m = {(0, 0): 0}; Q = [(0, 0)]; acc = set(); i = 0
    sink = None
    while i < len(Q):
        p, q = Q[i]; i += 1
        if op(p in A.acc if p is not None else False, q in B.acc if q is not None else False): acc.add(m[(p, q)])
        for a in SYMS:
            p2 = A.delta.get((p, a)) if p is not None else None
            q2 = B.delta.get((q, a)) if q is not None else None
            if p2 is None and q2 is None: continue
            k = (p2, q2)
            if k not in m: m[k] = len(Q); Q.append(k)
            d[(m[(p, q)], a)] = m[k]
    return minimize(d, acc, len(Q), SYMS)

# ---------------- the round relation as a graph ----------------
def flag(f, kind):
    if f == 'n': return {'ok': 'n', 'open': 'o', 'halt': 'h'}[kind]
    if f == 'o': return {'open': 'o', 'halt': 'h'}.get(kind)
    if f == 'h': return 'h' if kind == 'ok' else None

PROB = collections.Counter()
def beh(t, cs, start):
    try: return behaviours(t, cs, start)
    except Loop as e: PROB['loop ' + str(t)] += 1; return ()

def pre(D):
    """NFA (subset-constructed into a DFA) of canonical tapes whose round output is in D, or whose round halts."""
    # NFA state: (cs, flag, pend, dq) ; start: virtual.  Output fed to D starting from D's state 0 (after '^').
    def feed(dq, pend, items, final):
        p = list(pend)
        for x in items: p = push(p, x)
        if final:
            while p and p[-1] == 0: p.pop()
            tk = tokens(p); toks = [t for t, _ in tk] + ['$']; p = []
        else:
            tk = tokens(p)
            fin = tk[:-2] if len(tk) > 2 else []
            cnt = sum(n for t, n in fin); p = p[cnt:]; toks = [t for t, _ in fin]
        for t in toks:
            if dq is None: return None, None
            dq = D.delta.get((dq, t))
        return dq, tuple(p)
    ACC = 'ACC'
    def step_start(t1):
        out = set()
        for kind, seq, outc in LB:
            f0 = {'ok': 'n', 'open': 'o', 'halt': 'h'}[kind]
            for k2, cr, o in beh(t1, seq, True):
                f2 = flag(f0, k2)
                if f2 is None: continue
                if f2 == 'n':
                    dq, p = feed(0, (), tuple(outc) + o, False)
                    if dq is None: continue
                else: dq, p = None, ()
                out.add((cr, f2, p, dq))
        return out
    def step(st, t):
        cs, f, p, dq = st
        out = set()
        if t == '$':
            if f == 'n':
                for c in rreg_ok(cs):
                    dq2, _ = feed(dq, p, tuple(c), True)
                    if dq2 is not None and dq2 in D.acc: out.add(ACC)
            elif f == 'h':
                if rreg_ok(cs): out.add(ACC)
            elif rreg_halts(cs): out.add(ACC)
            return out
        for kind, cr, o in beh(t, cs, False):
            f2 = flag(f, kind)
            if f2 is None: continue
            if f2 == 'n':
                dq2, p2 = feed(dq, p, o, False)
                if dq2 is None: continue
            else:
                dq2, p2 = None, ()
            out.add((cr, f2, p2, dq2 if f2 == 'n' else None))
        return out
    # subset construction over input tokens (canonical alternation is intersected afterwards)
    start = frozenset(['START'])
    m = {start: 0}; Q = [start]; d = {}; acc = set(); i = 0
    cache = {}
    def stepset(S, t):
        out = set()
        for st in S:
            if st == ACC: continue
            k = (st, t)
            if k not in cache:
                cache[k] = frozenset(step_start(t)) if st == 'START' else frozenset(step(st, t))
            out |= cache[k]
        return frozenset(out)
    while i < len(Q):
        S = Q[i]; i += 1
        if ACC in S: acc.add(m[S])
        for t in SYMS:
            if t == '$' and S == start: continue
            S2 = stepset(S, t)
            if not S2: continue
            if t == '$':
                S2 = frozenset([ACC]) if ACC in S2 else frozenset()
                if not S2: continue
            if S2 not in m:
                m[S2] = len(Q); Q.append(S2)
                if len(Q) % 20000 == 0: print('   subsets', len(Q), flush=True)
            d[(m[S], t)] = m[S2]
    P = minimize(d, acc, len(Q), SYMS)
    return product(P, canon(), lambda a, b: a and b), len(Q)

def precut(D):
    """tapes B rest (B a run) with rest in D"""
    d = {}
    # new start state n0 = D.n; on a run B go to D's start 0; else nothing
    n0 = D.n
    for (q, a), q2 in D.delta.items(): d[(q, a)] = q2
    for B in RUNS: d[(n0, B)] = 0
    # renumber so the start is 0: swap n0 and 0
    def sw(q): return 0 if q == n0 else (n0 if q == 0 else q)
    d2 = {(sw(q), a): sw(q2) for (q, a), q2 in d.items()}
    acc = {sw(q) for q in D.acc}
    return minimize(d2, acc, D.n + 1, SYMS)

def union(A, B): return product(A, B, lambda a, b: a or b)
def same(A, B): return product(A, B, lambda a, b: a != b).acc == set()

def tape_toks(t):
    return [xs.ab(x[0]) if type(x) is list else None for x in t]

if __name__ == '__main__':
    sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py')
    import tr3
    from tok import Sim
    init = []
    sim = Sim()
    for R in (1, 2, 3, 5, 10, 30, 100, 300):
        sim = Sim(); sim.run(max_rounds=R)
        init.append([xs.ab(x) if type(x) is int else x for x in tr3.toks_of(sim.toks)] + ['$'])
    D = bad0(); print('D0', D.n, 'states', flush=True)
    it = 0
    while True:
        it += 1; a = time.time()
        P, nsub = pre(D); C = precut(D)
        D2 = union(union(D, P), C)
        hit = [i for i, t in enumerate(init) if D2.run(t)]
        print(f'iter {it}: pre {P.n} states ({nsub} subsets), D {D2.n} states, start tapes in D: {hit}, '
              f'problems {dict(PROB)}, {time.time()-a:.0f}s', flush=True)
        if hit: print('a start tape can reach a bad tape (in the abstraction)'); break
        if same(D, D2): print('D is closed: no start tape reaches a bad tape'); D = D2; break
        D = D2
        if it > 200: break
    pickle.dump((D.delta, D.acc, D.n), open('backD.pkl', 'wb'))
