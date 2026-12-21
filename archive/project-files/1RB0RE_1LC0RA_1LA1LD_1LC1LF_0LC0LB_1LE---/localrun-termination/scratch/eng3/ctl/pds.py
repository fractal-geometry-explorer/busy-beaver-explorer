"""Exact reachability (post*) for the local run of 1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---, with the tape right of
the head kept exactly as a pushdown stack and the tape left of the head (back to the wall W) abstracted by a DFA.

Start set: W 0101 0101 [B on 1] 1 T, T = empty or 0 {0,1}*, then blanks (bottom symbol '$' = 0^inf).
Reports the states in which the head can step onto the wall (exits) and whether a halt is reachable.
Usage: python3 pds.py K      (left DFA = last K cells of 'W'+left word)
"""
import sys
from collections import defaultdict

TM = "1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---"
ST = "ABCDEF"
RULES = {}
for qi, part in enumerate(TM.split('_')):
    for s in range(2):
        t = part[3 * s:3 * s + 3]
        if t[0] != '-':
            RULES[(ST[qi], str(s))] = (t[0], t[1], t[2])


class SuffixDFA:
    def __init__(self, k):
        self.k = k
        self.start = 'W'

    def delta(self, d, a):
        return (d + a)[-self.k:]

    def pre(self, d):
        if d == 'W':
            return [(None, 'W')]
        if 'W' in d or len(d) < self.k:
            return [(d[:-1], d[-1])]
        return [(c + d[:-1], d[-1]) for c in '01'] + [('W' + d[:-1], d[-1])]


def poststar(dfa, init_left, init_state, init_stack_auto, maxrel=10**8):
    """init_stack_auto: list of (src, sym, dst) for the stack language, from 'S' to final 'F'."""
    d0s = init_left if isinstance(init_left, list) else [init_left]
    exits = defaultdict(set)
    halts = set()
    rules_cache = {}

    def rules(p, g):
        key = (p, g)
        if key in rules_cache:
            return rules_cache[key]
        out = []
        if p[0] == 't':  # intermediate: (t, w) -> ((d1,q2), a w)
            _, d1, q2, a, w = p
            if g == w:
                out.append((('c', d1, q2), (a, w)))
            rules_cache[key] = out
            return out
        _, d, q = p
        s = '0' if g == '$' else g
        r = RULES.get((q, s))
        if r is None:
            halts.add((d, q, g))
        else:
            w, mv, q2 = r
            if mv == 'R':
                d2s = dfa.delta(d, w)
                if not isinstance(d2s, list):
                    d2s = [d2s]
                for d2 in d2s:
                    out.append((('c', d2, q2), ('$',) if g == '$' else ()))
            else:
                for d1, a in dfa.pre(d):
                    if a == 'W':
                        exits[q2].add((d, q, g))
                        continue
                    if g == '$':
                        t = ('t', d1, q2, a, w)
                        out.append((t, (w, '$')))
                    else:
                        out.append((('c', d1, q2), (a, w)))
        rules_cache[key] = out
        return out

    rel = set()
    relfrom = defaultdict(list)  # src -> [(sym,dst)]
    epsinto = defaultdict(list)  # m-state -> [p''] with (p'',eps,m)
    work = []
    for (src, sym, dst) in init_stack_auto:
        for d0 in d0s:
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
        if len(rel) > maxrel:
            raise RuntimeError('too big')
        p, g, q = t
        if p[0] not in ('c', 't'):
            # non-control source (m-state or initial state): propagate to eps-predecessors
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
    dfa = SuffixDFA(k)
    d = 'W'
    for a in '01010101':
        d = dfa.delta(d, a)
    # stack language: 1 1 ( $ | 0 {0,1}* $ )
    auto = [('S', '1', 'i1'), ('i1', '1', 'i2'), ('i2', '$', 'F'), ('i2', '0', 'i3'),
            ('i3', '0', 'i3'), ('i3', '1', 'i3'), ('i3', '$', 'F')]
    rel, exits, halts = poststar(dfa, d, 'B', auto)
    ctl = set((p[1], p[2], g) for (p, g, q) in rel if p[0] == 'c' and g is not None)
    print(f'K={k} rel={len(rel)} control-top pairs={len(ctl)}')
    print('exit states:', {q: len(v) for q, v in exits.items()})
    print('halt reachable:', bool(halts))
    for q, v in exits.items():
        if q != 'C':
            for x in sorted(v)[:10]:
                print('  bad exit', q, 'from', x)


if __name__ == '__main__':
    main()
