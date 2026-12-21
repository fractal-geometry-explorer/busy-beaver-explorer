"""Right side exact (stack, bottom marker M = c cells after the input), left side cut to its nearest K cells.
Checks the right-reach bound: the head never reaches M.  python3 pdsR.py K C"""
import sys
from collections import defaultdict
import pds
RULES = pds.RULES
def poststar(dfa, d0, stack_auto):
    exits = defaultdict(set); viol = set(); rc = {}
    def rules(p, g):
        if (p, g) in rc: return rc[(p, g)]
        out = []; _, d, q = p
        if g == 'M':
            viol.add((d, q)); rc[(p, g)] = out; return out
        r = RULES.get((q, g))
        if r is not None:
            w, mv, q2 = r
            if mv == 'R':
                out.append((('c', dfa.delta(d, w), q2), ()))
            else:
                for d1, a in dfa.pre(d):
                    if a == 'W': exits[q2].add(d); continue
                    out.append((('c', d1, q2), (a, w)))
        rc[(p, g)] = out; return out
    rel = set(); relfrom = defaultdict(list); epsinto = defaultdict(list); work = []
    for (src, sym, dst) in stack_auto:
        work.append((('c', d0, 'B') if src == 'S' else src, sym, dst))
    def addrel(t):
        rel.add(t); relfrom[t[0]].append((t[1], t[2]))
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
                else:
                    m = ('m', p2, w[0]); work.append((p2, w[0], m))
                    if (m, w[1], q) not in rel:
                        addrel((m, w[1], q))
                        for pp in epsinto.get(m, []): work.append((pp, w[1], q))
        else:
            if p not in epsinto[q]: epsinto[q].append(p)
            for (g2, q2) in list(relfrom.get(q, [])): work.append((p, g2, q2))
    return rel, exits, viol
k, c = int(sys.argv[1]), int(sys.argv[2])
dfa = pds.SuffixDFA(k)
d = 'W'
for a in '01010101': d = dfa.delta(d, a)
# stack: 1 1 (eps | 0 {0,1}*) 0^c M ; M is absorbing bottom (never popped)
auto = [('S', '1', 'i1'), ('i1', '1', 'i2'), ('i2', '0', 'i3'), ('i3', '0', 'i3'), ('i3', '1', 'i3')]
# from i2 or i3: 0^c M
for src in ('i2', 'i3'):
    prev = src
    for j in range(c):
        nxt = f'z{j}'
        auto.append((prev, '0', nxt)); prev = nxt
    auto.append((prev, 'M', 'F'))
auto = list(set(auto))
rel, exits, viol = poststar(dfa, d, auto)
print(f'K={k} C={c} rel={len(rel)} exits', {q: len(v) for q, v in exits.items()}, 'violations', len(viol))
