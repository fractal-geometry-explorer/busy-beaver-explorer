import sys, time
sys.path.insert(0, '/home/user/busy-beaver-explorer/tools/py/pdsexit')
import pds
from collections import defaultdict
from blankpds import poststar_blank
MP = '1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF'   # the machine in PR 93's frame (start C from blank)

def run(rrx, k, stack, far, q0, ret=False):
    m = pds.Machine(MP)
    F = pds.FarDFA(k, rrx)
    d = F.blank()
    for a in reversed(far): d = F.push(d, a)
    # poststar_blank expects a list of start controls and a stack consisting of W only; emulate a start stack
    rel, halts = poststar_blank2(m, k, q0, d, stack, F)
    return rel, halts, F

def poststar_blank2(m, k, q0, d0, stack, far):
    halts = set(); rc = {}
    def rules(p, g):
        if (p, g) in rc: return rc[(p, g)]
        _, d, q = p; out = []
        bit = '0' if g == 'W' else g
        r = m.rules.get((q, bit))
        if r is None: halts.add((d, q, g))
        else:
            w, mv, q2 = r
            if mv == 'L': out.append((('c', far.push(d, w), q2), ('W',) if g == 'W' else ()))
            else:
                for d1, a in far.pop(d): out.append((('c', d1, q2), (a, w, 'W') if g == 'W' else (a, w)))
        rc[(p, g)] = out; return out
    rel = set(); relfrom = defaultdict(list); epsinto = defaultdict(list); work = []
    # start stack: stack[0] on top, then ..., then W
    syms = list(stack) + ['W']
    prev = ('c', d0, q0)
    for i, s in enumerate(syms):
        nxt = 'F' if i == len(syms) - 1 else ('init', i)
        work.append((prev, s, nxt)); prev = nxt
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
                elif len(w) == 1: work.append((p2, w[0], q))
                else:
                    prevn = p2
                    for i, s in enumerate(w[:-1]):
                        mid = ('m', p2, w[i:])
                        tt = (prevn, s, mid)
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
    return rel, halts

if __name__ == '__main__':
    rrx = open(sys.argv[1]).read() if sys.argv[1].endswith('.txt') else sys.argv[1]
    k = int(sys.argv[2])
    t = time.time()
    # CfgL l=10 r=100100 : B on the top cell of l; stack = l; far = 1 r
    rel, halts, F = run(rrx, k, '10', '1' + '100100', 'B')
    print('K', k, 'DFA', F.nstates, 'rel', len(rel), 'halts', len(halts), '%.0fs' % (time.time() - t))
    for h in sorted(halts)[:10]: print('  ', h)
