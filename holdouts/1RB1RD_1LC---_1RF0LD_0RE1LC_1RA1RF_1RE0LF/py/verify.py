"""Check the macro model against direct simulation: every left-sweep event (C entered from B, or from D entered from A),
the step count and the whole tape (from the first to the last 1, head position) must agree."""
import sys
from sim import T
from macro import Macro, Halt
N = int(sys.argv[1])
m = Macro()
tape = {}; p = 0; s = 'A'; prev = None; t = 0
ok = 0
while t < N:
    c = tape.get(p, 0); w, d, ns = T[(s, c)]
    tape[p] = w; p += d; pprev = prev; prev = s; s = ns; t += 1
    if s == 'C' and (prev == 'B' or (prev == 'D' and pprev == 'A')):
        assert m.t == t, (m.t, t)
        lo = min(k for k, v in tape.items() if v); hi = max(k for k, v in tape.items() if v)
        st = ''.join(str(tape.get(k, 0)) for k in range(lo, hi + 1))
        mt, h = m.tape()
        assert st == mt and h == p - lo, (t, st, mt, h, p - lo)
        ok += 1
        m.run_ls()
print('agree at', ok, 'events up to step', t)
