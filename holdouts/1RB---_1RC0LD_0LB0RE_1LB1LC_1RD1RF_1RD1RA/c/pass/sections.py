#!/usr/bin/env python3
"""Run sympass from the middle of a pass, with an unknown stack L on the left and unknown cells R on the right (needs z3-solver).
  sections.py sweep    the sweep of a pass has run past a block with no a after its b's: L [F] 0 b 0 a (next block)
  sections.py return   the head comes back into the stack L 1^k (01)^m with a^p 0 0 (101)^q R (shifted by a cell) on its right
Prints how often each outcome occurs: LEFT-S = the head enters L in state S, OPEN = it reads R, HALT / BIRTH = danger."""
import collections, sys
import z3
import sympass as S
def go(name, state, left, right, cons):
    out = S.run(right, cons, state='ABCDEF'.index(state), left=left)
    print('%-46s %s' % (name, dict(collections.Counter(o[0] for o in out))), flush=True)
k, m, p, q, y, z, c = z3.Ints('k m p q y z c')
if sys.argv[1] == 'sweep':
    for text, cs in (('0 b 0 a b:y a:z 0 a R', ['z>=1']), ('0 b 0 a b:y 0 a R', []), ('0 b 0 a b:c 1', [])):
        blocks, vs = S.parse(text); go('L [F] ' + text + ' ' + ' '.join(cs), 'F', [['L', 1]], blocks, [v >= 0 for v in vs.values()] + [eval(x, {}, vs) for x in cs])
else:
    left = lambda: [['L', 1], ['1', k], ['10', m], ['0', 1]]; cs = [k >= 1, m >= 0, p >= 0, q >= 1]; rest = [['00', 1], ['101', q], ['R', 1]]
    for st, pre in (('B', [['1', 1], ['01', p]]), ('B', [['11', 1], ['01', p]]), ('C', [['11', 1], ['01', p]]), ('D', [['1', 1]])):
        go('L 1^k (01)^m 0 [%s] %s 00 (101)^q R' % (st, ' '.join('(%s)^%s' % (w, e) if e is p else w for w, e in pre)), st, left(), pre + rest, cs)
