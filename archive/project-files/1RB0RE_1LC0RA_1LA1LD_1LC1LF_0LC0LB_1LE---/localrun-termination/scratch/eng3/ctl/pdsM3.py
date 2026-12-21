"""Right-reach bound with a mode for the cells beyond the window.  Right side = (window of the nearest K cells over
0/1/M, mode).  Modes: 'B' all cells beyond are 0 (M already in or left of the window); ('Z', j) exactly j zeros then
M then zeros (j = ZC means at least ZC); 'F' unknown cells, then at least ZC zeros, then M.  Start: M sits C cells
after the input.  The head stepping onto M is a violation; a mode that cannot be represented is 'imprecise'.
python3 pdsM2.py K C ZC"""
import sys, itertools
from collections import defaultdict
import pdsL
RULES = pdsL.RULES

class Abs:
    """Right side beyond the window: 'B' all zeros; ('Z', j) exactly j zeros then M (j < cap); ('Z', cap) at least
    cap zeros then M; ('F', j) unknown cells, then exactly j zeros, then M (j < cap); ('F', cap) at least cap."""
    def __init__(self, k, cap):
        self.k, self.cap = k, cap
        self.imprecise = set()
    def push(self, d, w):
        win, mode = d
        new = w + win
        x = new[self.k:]; new = new[:self.k]
        if mode == 'B':
            m2 = ('Z', 0) if x == 'M' else 'B'
        elif mode[0] == 'F':
            assert x != 'M'
            m2 = mode
        else:
            j = mode[1]
            if x == '0': m2 = ('Z', min(j + 1, self.cap))
            elif x == '1': m2 = ('F', j)
            else: raise Exception('two M')
        return [(new, m2)]
    def zeros_after(self, j):
        """the next cell is the first of j (or >= cap if j == cap) zeros before M: modes for the rest"""
        if j == self.cap: return [('Z', self.cap), ('Z', self.cap - 1)]
        return [('Z', j - 1)]
    def pops(self, d):
        win, mode = d
        a, rest = win[0], win[1:]
        out = []
        if mode == 'B':
            out.append((a, (rest + '0', 'B')))
        else:
            j = mode[1]
            if mode[0] == 'F':
                for f in '01': out.append((a, (rest + f, mode)))
            if j == 0: out.append((a, (rest + 'M', 'B')))
            else:
                for m2 in self.zeros_after(j): out.append((a, (rest + '0', m2)))
        return out

def alpha(stream_prefix, k, cap, c):
    s = stream_prefix + '0' * c + 'M' + '0' * (k + 2)
    win = s[:k]
    if 'M' in win: return (win, 'B')
    u = stream_prefix[k:] if len(stream_prefix) > k else ''
    if u: return (win, ('F', min(c, cap)))
    z = s[k:].index('M')
    return (win, ('Z', min(z, cap)))

def initial_states(k, cap, c):
    out = set()
    for n in range(0, k + 4):
        for bits in itertools.product('01', repeat=n):
            e = ''.join(bits)
            if e and e[0] != '0': continue
            out.add(alpha('1' + e, k, cap, c))
    return sorted(out, key=str)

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
                for d2 in dfa.push(d, w): out.append((('c', d2, q2), ()))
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

def build(k, c, zc):
    dfa = Abs(k, zc)
    inits = initial_states(k, zc, c)
    word = ['1'] + list('10101010') + ['W']
    auto = []; prev = 'S'
    for i, a in enumerate(word):
        nxt = 'F' if i == len(word) - 1 else f's{i}'
        auto.append((prev, a, nxt)); prev = nxt
    return dfa, inits, word, poststar(dfa, inits, 'B', auto)

if __name__ == '__main__':
    k, c, zc = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    dfa, inits, word, (rel, exits, halts, viol) = build(k, c, zc)
    print(f'K={k} C={c} ZC={zc} inits={len(inits)} rel={len(rel)} exits', {q: len(v) for q, v in exits.items()},
          'halt', bool(halts), 'violations', len(viol), 'imprecise', len(dfa.imprecise))
