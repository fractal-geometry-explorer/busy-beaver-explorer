"""The end counter of 1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC (the regime after w = 36), 7 December 2026.

Block tail:  0^Z  [k counter words over 1100 1101 0100 0101]  (1001)^n  1000  0^inf.
Only E-sends reach it (A-sends stop at the low digits), plus, at some epochs, one travelling "2 1" from the clean-up.

  python3 endcounter.py      # for k = 5, 4, 3, 2: the cycle of the counter under E-sends, and what an arriving
                             # "2 1" does from every phase of that cycle (counter words left, phase reached)
"""
import sys
from rlmodel import Tape
CA = {'1100', '1101', '0100', '0101'}
def tail(tp):
    out = []
    for w, c in tp.segs:
        s = ''.join(map(str, w))
        if s == '1001': break
        if s == '0110': continue
        out.append((s, c))
    return tuple(out)
def mk(words, row=300, pre=()):
    return Tape('0' * 63, [('0110', 20)] + list(pre) + [('0110', 6)] + list(words) + [('1001', row), ('1000', 1)])
def cycle(words):
    tp = mk([(x, 1) for x in words]); seen = {}; states = []
    for i in range(3000):
        k = tail(tp)
        if k in seen: return states[seen[k]:]
        seen[k] = i; states.append(k)
        assert tp.block(4) in (1, 3); tp.norm()
def arrival(state, cyc, sends=200):
    tp = mk(state, pre=[('1110', 1), ('0010', 1)])
    for n in range(sends):
        assert tp.block(4) in (1, 3), 'head came back in another state'
        tp.norm()
    k = tail(tp); words = sum(c for w, c in k)
    clean = all(w in CA for w, c in k) and [''.join(map(str, w)) for w, c in tp.segs[-3:-1]] == ['1001', '1000']
    return words, clean, (cyc.index(k) if k in cyc else None)
if __name__ == '__main__':
    for start in ['1100,0101,1100,0101,1101', '1100,0100,1100,1101', '1100,0100,0101', '1100,0101']:
        cyc = cycle(start.split(','))
        k = sum(c for w, c in cyc[0])
        res = [arrival(s, cyc) for s in cyc]
        shrink = [i for i, r in enumerate(res) if r[0] != k]
        print('k = %d: cycle of %d E-sends; a "2 1" arriving at phase i leaves %d words at %d of %d phases %s; '
              'tail clean after 200 sends: %s' % (k, len(cyc), k, len(cyc) - len(shrink), len(cyc),
              ('(shrinks at phases %s)' % shrink) if shrink else '(never shrinks)', all(r[1] for r in res if r[0] == k)))
        if k == 3: print('   k = 3 phase map under an arrival:', [r[2] for r in res])
