"""Phase starts (and halt) of the run from  E> 0 1 0 W.  usage: tracephases.py W [log10]"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py'))
from clock import Hybrid, sci
M = "1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE"
W = bytes(int(ch) for ch in sys.argv[1]); lim = 10 ** (int(sys.argv[2]) if len(sys.argv) > 2 else 60)
h = Hybrid(M, size=1 << 16); p = h.pos
h.tp[p:p + 3] = bytes([0, 1, 0]); h.tp[p + 3:p + 3 + len(W)] = W
h.st = 4; h.lo = p; h.hi = p + 2 + len(W)
s = lambda x: ''.join(map(str, x))
prev = None
for t, L, W2 in h.visits(lim):
    if t == 'HALT':
        tp = h.tp; a = h.lo
        print('HALT at', sci(L) if not isinstance(L, str) else L, 'tape', s(tp[a:h.pos]) + '[D]' + s(tp[h.pos:h.hi + 1])); break
    if prev is None or L != prev + 2:
        print('START', sci(t), 'L', L, '|W|', len(W2), s(W2))
    elif True:
        pass
    prev = L
    last = (t, L, W2)
print('last visit', sci(last[0]), 'L', last[1], s(last[2]))
