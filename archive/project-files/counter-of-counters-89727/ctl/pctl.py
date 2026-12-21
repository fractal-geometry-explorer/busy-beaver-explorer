"""CTL search with 'periodic-run' automata: a side's stream state = (first K cells, distance to the first break of
2-periodicity, next R-1 gaps between breaks), lengths exact up to C then mod M.  Deterministic prepend => valid
automaton for TM.CTL (edge (q,x,q') iff q = prepend(q',x))."""
import sys
from collections import deque, defaultdict
sys.path.insert(0, '/home/user/busy-beaver-explorer/tools/py')
from bbtools.machine import Machine, STATES
H = 2; INF = -1
def canon(w):
    w = list(w)
    for i in range(len(w)-1, 0, -1):
        if w[i] == H and w[i-1] == 0: w[i-1] = H
    if w and w[0]==0 and len(w)==1: pass
    return tuple(w)
class Abs:
    def __init__(s, K, R, C, M): s.K, s.R, s.C, s.M = K, R, C, M
    def inc(s, c):
        if c == INF: return INF
        if c < s.C: return c+1
        if c == s.C: return s.C+1
        return s.C+1 + ((c-s.C-1+1) % s.M)
    def blank(s): return ((H,)*s.K, INF, (INF,)*(s.R-1))
    def prepend(s, q, x):
        win, a0, gaps = q
        s1 = 0 if win[0] == H else win[0]          # new s[1] is old s[0]
        nw = canon((x,)+win[:s.K-1])
        if nw == (H,)*s.K: return s.blank()
        # break at new position 0 iff x != new s[2] = old s[1]
        o1 = 0 if (s.K < 2 or win[1] == H) else win[1]
        if x == o1: return (nw, s.inc(a0) if a0 != INF else INF, gaps)
        return (nw, 0, ((s.inc(a0) if a0 != INF else INF),)+gaps[:s.R-2]) if s.R > 1 else (nw, 0, ())
class Auto:
    def __init__(s, A, states):
        s.A = A; s.states = list(states); s.index = {q:i for i,q in enumerate(s.states)}
        s.rev = defaultdict(list)    # q -> [(x,q')]
        for q2 in s.states:
            for x in (0,1):
                q = A.prepend(q2, x)
                if q in s.index: s.rev[q].append((x, q2))
        s.accq = A.blank()
    def pops(s, q):
        out = list(s.rev[q])
        if q == s.accq and (0, q) not in out: out.append((0, q))
        return out
def search(machine, A, max_rounds=400, maxS=2_000_000, verbose=True):
    m = Machine.parse(machine)
    WL, WR = {A.blank()}, {A.blank()}
    for rnd in range(max_rounds):
        AL, AR = Auto(A, WL), Auto(A, WR)
        start = (0, A.blank(), A.blank())
        seen = {start}; todo = deque([start]); need = set(); halts = []
        while todo:
            st, ql, qr = todo.popleft()
            for x, qr2 in AR.pops(qr):
                t = m.table[st][x]
                if t is None: halts.append((st, ql, qr)); continue
                w, d, s2 = t
                if d == 1:
                    p = A.prepend(ql, w)
                    if p not in AL.index: need.add(('L', p)); continue
                    outs = [(s2, p, qr2)]
                else:
                    p1 = A.prepend(qr2, w)
                    if p1 not in AR.index: need.add(('R', p1)); continue
                    outs = []
                    for y, ql2 in AL.pops(ql):
                        p0 = A.prepend(p1, y)
                        if p0 not in AR.index: need.add(('R', p0)); continue
                        outs.append((s2, ql2, p0))
                for n in outs:
                    if n not in seen:
                        seen.add(n); todo.append(n)
            if len(seen) > maxS: return None, 'too big'
        if verbose: print('round', rnd, len(WL), len(WR), len(seen), 'need', len(need), 'halts', len(halts), flush=True)
        if halts and not need: return (AL, AR, seen, halts), 'halts'
        if not need: return (AL, AR, seen, []), 'closed'
        for side, p in need: (WL if side == 'L' else WR).add(p)
    return None, 'rounds'
if __name__ == '__main__':
    M = sys.argv[1]; K, R, C, Mo = map(int, sys.argv[2:6])
    res, why = search(M, Abs(K, R, C, Mo))
    print(why)
    if res and why == 'halts':
        for h in res[3][:10]: print('  halt', STATES[h[0]], h[1], h[2])
