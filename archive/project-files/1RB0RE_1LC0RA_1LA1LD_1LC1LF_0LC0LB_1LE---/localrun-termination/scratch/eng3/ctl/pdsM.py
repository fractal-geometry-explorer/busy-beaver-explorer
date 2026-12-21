"""pdsL.py plus a right-reach bound: a marker cell M sits C cells after the input X = 1 1 encC(T); beyond it all
cells are 0. The right side is cut to its nearest K cells over {0,1,M}; the head stepping onto M is a violation.
python3 pdsM.py K C"""
import sys
from collections import defaultdict
import pdsL
RULES = pdsL.RULES

class SuffixDFAM:
    """state = nearest K right cells, nearest first (string over 0,1,M)"""
    def __init__(self, k):
        self.k = k
    def push(self, d, w):          # left move: written cell becomes nearest
        return (w + d)[:self.k]
    def pops(self, d):             # right move: (new head cell, new d) options
        a = d[0]; rest = d[1:]
        if 'M' in d:
            fills = '0'
        else:
            fills = '01M'
        return [(a, rest + f) for f in fills]

def initial_states(k, c):
    # stream after the head: '1' + encC(T) + '0'*c + 'M' + '0'*inf ; encC(T) = '' or '0'{0,1}*
    # nearest k cells: enumerate via small automaton over prefixes: generate all strings of length k that are
    # prefixes of such streams.
    out = set()
    tail = '0' * c + 'M' + '0' * k
    # encC(T) of length n < k explicitly; length >= k-1: any string starting with 0 fills the window
    import itertools
    for n in range(0, k + 1):
        for bits in itertools.product('01', repeat=n):
            e = ''.join(bits)
            if e and e[0] != '0':
                continue
            s = '1' + e + tail
            out.add(s[:k])
    return sorted(out)

def poststar(dfa, inits, init_state, stack_auto):
    exits = defaultdict(set); halts = set(); viol = set(); rc = {}
    def rules(p, g):
        key = (p, g)
        if key in rc: return rc[key]
        out = []
        _, d, q = p
        if g == 'W':
            exits[q].add(d); rc[key] = out; return out
        r = RULES.get((q, g))
        if r is None:
            halts.add((d, q))
        else:
            w, mv, q2 = r
            if mv == 'L':
                out.append((('c', dfa.push(d, w), q2), ()))
            else:
                for a, d1 in dfa.pops(d):
                    if a == 'M':
                        viol.add((d, q)); continue
                    out.append((('c', d1, q2), (a, w)))
        rc[key] = out
        return out
    rel = set(); relfrom = defaultdict(list); epsinto = defaultdict(list); work = []
    for (src, sym, dst) in stack_auto:
        for d0 in inits:
            work.append((('c', d0, init_state) if src == 'S' else src, sym, dst))
    def addrel(t):
        rel.add(t); relfrom[t[0]].append((t[1], t[2]))
    while work:
        t = work.pop()
        if t in rel: continue
        addrel(t)
        p, g, q = t
        if p[0] != 'c':
            for pp in epsinto.get(p, []): work.append((pp, g, q))
            continue
        if g is not None:
            for (p2, w) in rules(p, g):
                if len(w) == 0: work.append((p2, None, q))
                else:
                    m = ('m', p2, w[0])
                    work.append((p2, w[0], m))
                    if (m, w[1], q) not in rel:
                        addrel((m, w[1], q))
                        for pp in epsinto.get(m, []): work.append((pp, w[1], q))
        else:
            if p not in epsinto[q]: epsinto[q].append(p)
            for (g2, q2) in list(relfrom.get(q, [])): work.append((p, g2, q2))
    return rel, exits, halts, viol

def build(k, c):
    dfa = SuffixDFAM(k)
    inits = initial_states(k, c)
    word = ['1'] + list('10101010') + ['W']
    auto = []; prev = 'S'
    for i, a in enumerate(word):
        nxt = 'F' if i == len(word) - 1 else f's{i}'
        auto.append((prev, a, nxt)); prev = nxt
    return dfa, inits, word, poststar(dfa, inits, 'B', auto)

if __name__ == '__main__':
    k, c = int(sys.argv[1]), int(sys.argv[2])
    dfa, inits, word, (rel, exits, halts, viol) = build(k, c)
    print(f'K={k} C={c} inits={len(inits)} rel={len(rel)} exits', {q: len(v) for q, v in exits.items()},
          'halt', bool(halts), 'violations', len(viol))
