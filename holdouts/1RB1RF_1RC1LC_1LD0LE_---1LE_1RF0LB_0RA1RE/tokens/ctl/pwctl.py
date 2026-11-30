"""Closed-set search with prefix+window automata on both sides.

Each side is read from its far end toward the head. A side's state is: '' (blank so far), or the cells read since the
first 1, kept exactly while at most m+k long, otherwise as (first m cells, last k cells). The right side (which
includes the head cell) can also carry G: the number of cells read since the last 000 inside the word, capped at N
(N means 'none within N'). Abstract configuration: (state, left, right). Least closed set from blank; reports halts.
usage: pwctl.py MACHINE mL kL mR kR N [maxconfigs]"""
import sys
from collections import deque
sys.setrecursionlimit(10000)
M = sys.argv[1]; mL, kL, mR, kR, N = map(int, sys.argv[2:7]); MAX = int(sys.argv[7]) if len(sys.argv) > 7 else 5_000_000
T = {}
for qi, part in enumerate(M.split('_')):
    for b in (0, 1):
        tr = part[3*b:3*b+3]
        T[(qi, b)] = None if tr[0] == '-' else (int(tr[0]), 1 if tr[1] == 'R' else -1, 'ABCDEF'.index(tr[2]))

class Side:
    def __init__(s, m, k, gap):
        s.m, s.k, s.gap = m, k, gap; s.pc = {}
    # state: (body, g) where body is str (exact) or (P, W); g gap counter or None
    def push(s, q, x):
        body, g = q
        if body == '' and x == '0':
            return q
        if isinstance(body, str):
            nb = body + x
            if len(nb) > s.m + s.k: nb = (nb[:s.m], nb[-s.k:])
            last = nb if isinstance(nb, str) else nb[1]
        else:
            nb = (body[0], (body[1] + x)[-s.k:]); last = nb[1]
        if s.gap is not None:
            if last.endswith('000'): ng = 0
            else: ng = min(g + 1, s.gap)
        else: ng = None
        return (nb, ng)
    def pops(s, q):
        """all (x, q0) with push(q0, x) == q"""
        if q in s.pc: return s.pc[q]
        body, g = q; out = []
        gs = [None] if s.gap is None else ([g - 1] if 0 < g < s.gap else ([s.gap - 1, s.gap] if g == s.gap else list(range(0, s.gap + 1))))
        if body == '':
            out.append(('0', q))
        else:
            if isinstance(body, str):
                x = body[-1]; cands = [body[:-1]] if len(body) > 1 else ['']
            else:
                P, W = body; x = W[-1]
                cands = [P + z + W[:-1] for z in '01'] + [(P, z + W[:-1]) for z in '01']
                cands = [c for c in cands if not isinstance(c, str) or len(c) == s.m + s.k]
            for c in cands:
                for g0 in gs:
                    if s.gap is not None and g0 is not None and g0 < 0: continue
                    q0 = (c, g0 if s.gap is not None else None)
                    if c == '' and s.gap is not None and g0 != s.gap: continue
                    if s.push(q0, x) == q: out.append((x, q0))
        s.pc[q] = out
        return out

L = Side(mL, kL, None); R = Side(mR, kR, N if N > 0 else None)
blankL = ('', None); blankR = ('', N if N > 0 else None)
start = (0, blankL, blankR)
seen = {start}; todo = deque([start]); halts = []
while todo:
    st, ql, qr = todo.popleft()
    for x, r in R.pops(qr):
        t = T[(st, int(x))]
        if t is None:
            halts.append((st, ql, qr)); continue
        w, d, s2 = t
        if d == 1:
            outs = [(s2, L.push(ql, str(w)), r)]
        else:
            r1 = R.push(r, str(w))
            outs = [(s2, l, R.push(r1, y)) for y, l in L.pops(ql)]
        for n in outs:
            if n not in seen:
                seen.add(n); todo.append(n)
    if len(seen) > MAX: print('too big', len(seen)); break
print('configs', len(seen), 'halts', len(halts))
for h in halts[:5]: print(h)
