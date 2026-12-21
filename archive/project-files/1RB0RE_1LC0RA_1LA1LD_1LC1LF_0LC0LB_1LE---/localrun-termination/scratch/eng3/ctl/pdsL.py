"""Mirror of pds.py: the tape LEFT of the head (back to the wall) is kept exactly as a pushdown stack (bottom W),
the tape right of the head (the input side) is abstracted by a DFA read from the blank far end toward the head.

python3 pdsL.py K   (right DFA = nearest K cells)
"""
import sys
from collections import defaultdict
import pds

TM = pds.TM
RULES = pds.RULES


class SuffixDFA0:
    def __init__(self, k):
        self.k = k
        self.start = '0' * k

    def delta(self, d, a):
        return (d + a)[-self.k:]

    def pre(self, d):
        return [(c + d[:-1], d[-1]) for c in '01']


def initial_states(dfa):
    # words rev(encC T) + '1' with encC T = '' or 0{0,1}*  ->  ('' | {0,1}* 0) then '1'
    reach = set()
    allw = {dfa.start}
    fr = [dfa.start]
    while fr:
        nf = []
        for d in fr:
            for a in '01':
                e = dfa.delta(d, a)
                if e not in allw:
                    allw.add(e); nf.append(e)
        fr = nf
    ends0 = set(dfa.delta(d, '0') for d in allw)
    for d in ends0 | {dfa.start}:
        reach.add(dfa.delta(d, '1'))
    return sorted(reach)


def poststar(dfa, inits, init_state, stack_auto):
    """Stack: head cell on top, then cells toward the wall, bottom 'W'. Control (d, q), d = abstract right side."""
    exits = defaultdict(set)
    halts = set()
    rc = {}

    def rules(p, g):
        key = (p, g)
        if key in rc:
            return rc[key]
        out = []
        if p[0] == 't':
            _, d1, q2, a, w = p
            if g == w:
                out.append((('c', d1, q2), (a, w)))
            rc[key] = out
            return out
        _, d, q = p
        if g == 'W':
            exits[q].add(d)
            rc[key] = out
            return out
        r = RULES.get((q, g))
        if r is None:
            halts.add((d, q))
        else:
            w, mv, q2 = r
            if mv == 'L':  # moving toward the wall = popping the stack: written cell goes to the right side
                out.append((('c', dfa.delta(d, w), q2), ()))
            else:  # moving right: pop a cell from the abstract right side, push it on the stack
                for d1, a in dfa.pre(d):
                    out.append((('c', d1, q2), (a, w)))
        rc[key] = out
        return out

    rel = set()
    relfrom = defaultdict(list)
    epsinto = defaultdict(list)
    work = []
    for (src, sym, dst) in stack_auto:
        for d0 in inits:
            s2 = ('c', d0, init_state) if src == 'S' else src
            work.append((s2, sym, dst))

    def addrel(t):
        rel.add(t)
        relfrom[t[0]].append((t[1], t[2]))

    while work:
        t = work.pop()
        if t in rel:
            continue
        addrel(t)
        p, g, q = t
        if p[0] not in ('c', 't'):
            for pp in epsinto.get(p, []):
                work.append((pp, g, q))
            continue
        if g is not None:
            for (p2, w) in rules(p, g):
                if len(w) == 0:
                    work.append((p2, None, q))
                elif len(w) == 1:
                    work.append((p2, w[0], q))
                else:
                    m = ('m', p2, w[0])
                    work.append((p2, w[0], m))
                    if (m, w[1], q) not in rel:
                        addrel((m, w[1], q))
                        for pp in epsinto.get(m, []):
                            work.append((pp, w[1], q))
        else:
            if p not in epsinto[q]:
                epsinto[q].append(p)
            for (g2, q2) in list(relfrom.get(q, [])):
                work.append((p, g2, q2))
    return rel, exits, halts


def main():
    k = int(sys.argv[1])
    dfa = SuffixDFA0(k)
    inits = initial_states(dfa)
    # stack: head cell 1, then 1 0 1 0 1 0 1 0 (nearest first), then W
    word = ['1'] + list('10101010') + ['W']
    auto = []
    prev = 'S'
    for i, a in enumerate(word):
        nxt = 'F' if i == len(word) - 1 else f's{i}'
        auto.append((prev, a, nxt))
        prev = nxt
    rel, exits, halts = poststar(dfa, inits, 'B', auto)
    print(f'K={k} rel={len(rel)} exits', {q: len(v) for q, v in exits.items()}, 'halt', bool(halts))


if __name__ == '__main__':
    main()
