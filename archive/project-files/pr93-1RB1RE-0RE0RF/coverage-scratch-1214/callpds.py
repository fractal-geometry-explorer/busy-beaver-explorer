"""Exit states of a call: CfgR l r = l A> 0100 r, wall = l. Stack = cells between wall and head (head cell on top),
far = 100 r with r in a regular language (FarDFA). Machine = the real machine in PR 93's frame (halt = E reads 1)."""
import sys, time
sys.path.insert(0, '/home/user/busy-beaver-explorer/tools/py/pdsexit')
import pds
from collections import defaultdict
MP = '1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF'
def starts_for(F, k, rx_check=None):
    """all (window, state) of far sides in F's language (whole side accepted)"""
    blank = F.blank(); seen = {blank}; fr = [blank]
    while fr:
        d = fr.pop()
        for a in '01':
            e = F.push(d, a)
            if e not in seen: seen.add(e); fr.append(e)
    out = []
    for (w, s) in seen:
        t = s
        for c in w: t = F.delta[(t, c)]   # push window cells (far-most first) into the DFA
        if t in F.accepting: out.append((w, s))
    return out
if __name__ == '__main__':
    rrx = open(sys.argv[1]).read() if sys.argv[1].endswith('.txt') else sys.argv[1]
    k = int(sys.argv[2])
    F = pds.FarDFA(k, '100(' + rrx + ')')
    ds = starts_for(F, k)
    m = pds.Machine(MP)
    t = time.time()
    rel, events, halts = pds.poststar(m, k, [('A', ds, pds.stack_nfa(['0']))], far=F)
    exits = {e: v for e, v in events.items()}
    print('K', k, 'DFA', F.nstates, 'starts', len(ds), 'rel', len(rel), 'halts', len(halts), '%.0fs' % (time.time() - t))
    for e, v in exits.items():
        wins = defaultdict(int)
        for (d, q) in v: wins[d[0][-1]] += 1
        print('  ', e, 'count', len(v), 'last written cell:', dict(wins))
    for h in sorted(halts)[:5]: print('  halt', h)
