"""Left side exact (stack, blank bottom); right side = window K + DFA of a language N with 'dead' = invariant broken.
A push that makes the right side's DFA state dead is an error event (the invariant would be violated): if no error
and no halt is reachable, the invariant holds along every run and no halt happens."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'py'))
sys.path.insert(0, os.path.join(HERE, '..', '..', '..', 'tools', 'py', 'pdsexit'))
import sys, time
import pds
from collections import defaultdict
MP = '1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF'

def dead_states(F):
    # states from which no accepting state is reachable
    rev = defaultdict(set)
    for (s, a), t in F.delta.items(): rev[t].add(s)
    good = set(F.accepting); fr = list(good)
    while fr:
        t = fr.pop()
        for s in rev[t]:
            if s not in good: good.add(s); fr.append(s)
    return {s for s in range(F.nstates)} - good

def run(m, k, F, q0, d0, stack):
    dead = dead_states(F)
    halts = set(); errors = set(); rc = {}
    def rules(p, g):
        if (p, g) in rc: return rc[(p, g)]
        _, d, q = p; out = []
        bit = '0' if g == 'W' else g
        r = m.rules.get((q, bit))
        if r is None: halts.add((d, q, g))
        else:
            w, mv, q2 = r
            if mv == 'L':
                d2 = F.push(d, w)
                if d2[1] in dead: errors.add((d, q, g, w))
                else: out.append((('c', d2, q2), ('W',) if g == 'W' else ()))
            else:
                for d1, a in F.pop(d):
                    if d1[1] in dead: continue
                    out.append((('c', d1, q2), (a, w, 'W') if g == 'W' else (a, w)))
        rc[(p, g)] = out; return out
    rel = set(); relfrom = defaultdict(list); epsinto = defaultdict(list); work = []
    syms = list(stack) + ['W']; prev = ('c', d0, q0)
    for i, s in enumerate(syms):
        nxt = 'F' if i == len(syms) - 1 else ('init', i); work.append((prev, s, nxt)); prev = nxt
    def addrel(t): rel.add(t); relfrom[t[0]].append((t[1], t[2]))
    while work:
        t = work.pop()
        if t in rel: continue
        addrel(t); p, g, q = t
        if p[0] != 'c':
            for pp in epsinto.get(p, []): work.append((pp, g, q))
            continue
        if g is not None:
            for (p2, w) in rules(p, g):
                if len(w) == 0: work.append((p2, None, q))
                elif len(w) == 1: work.append((p2, w[0], q))
                else:
                    prevn = p2
                    for i, s in enumerate(w[:-1]):
                        mid = ('m', p2, w[i:]); tt = (prevn, s, mid)
                        if i == 0: work.append(tt)
                        elif tt not in rel:
                            addrel(tt)
                            for pp in epsinto.get(prevn, []): work.append((pp, s, mid))
                        prevn = mid
                    tt = (prevn, w[-1], q)
                    if tt not in rel:
                        addrel(tt)
                        for pp in epsinto.get(prevn, []): work.append((pp, w[-1], q))
        else:
            if p not in epsinto[q]: epsinto[q].append(p)
            for (g2, q2) in list(relfrom.get(q, [])): work.append((p, g2, q2))
    return rel, halts, errors

import heapq, itertools
def shortest_stack(rel, ctrl, first):
    tr = defaultdict(list)
    for (p, g, q) in rel: tr[p].append((g, q))
    # Dijkstra on (node) with word
    start = []
    for (g, q) in tr[ctrl]:
        if g == first: start.append((1, q, first))
    import itertools; cnt=itertools.count(); pq = [(len(w), next(cnt), q, w) for (_, q, w) in start]; seen = set()
    while pq:
        n, _, x, w = heapq.heappop(pq)
        if x == 'F': return w
        if x in seen: continue
        seen.add(x)
        for (g, y) in tr[x]:
            if g is None: heapq.heappush(pq, (n, next(cnt), y, w))
            else: heapq.heappush(pq, (n + 1, next(cnt), y, w + g))
    return None

if __name__ == '__main__':
    rx = sys.argv[1]; k = int(sys.argv[2]); side = sys.argv[3] if len(sys.argv) > 3 else 'leftstack'
    if side == 'leftstack':
        m = pds.Machine(MP); F = pds.FarDFA(k, rx)
        d = F.blank()
        for a in reversed('1100100'): d = F.push(d, a)
        args = ('B', d, '10')
    else:
        m = pds.Machine(MP, mirrored=True); F = pds.FarDFA(k, rx)
        d = F.blank()
        for a in reversed('0'): d = F.push(d, a)
        args = ('B', d, '11100100')
    t = time.time()
    rel, halts, errors = run(m, k, F, *args)
    print(side, 'K', k, 'DFA', F.nstates, 'dead', len(dead_states(F)), 'rel', len(rel), 'halts', len(halts), 'errors', len(errors), '%.0fs' % (time.time() - t))
    for (dd, q, g) in sorted(halts)[:4]: print('  halt', dd, q, g, shortest_stack(rel, ('c', dd, q), g))
    for e in sorted(errors)[:4]: print('  err', e, shortest_stack(rel, ('c', e[0], e[1]), e[2]))
