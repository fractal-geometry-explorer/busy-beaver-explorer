"""Check the fitted marker map of 1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC against the exact accelerated run
(wordsim): at every moment the head, in B, is left of all non-blank cells and the tape reads 0 0 a^k0 b ... 1, the
list must be F of the previous list.  usage: python3 m1_check.py SECONDS"""
import sys, time
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC/py')
from map import F, parse
from wordsim import Sim
M = '1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC'
s = Sim(M, ['10', '110'])
t0 = time.time(); prev = None; n = 0; lastL = 1
while time.time() - t0 < float(sys.argv[1]):
    s.step()
    if s.q == 1 and not s.L:
        cells, h = s.cells()
        st = ''.join(map(str, cells[h:]))
        st = st.rstrip('0')
        # the P form: B> 0 0 a^k0 b ... 1 (the head two cells left of the first 1)
        g = parse(st) if st.startswith('001') else None
        if g is not None:
            if prev is not None and F(prev) != g:
                print('MISMATCH', s.steps, prev, F(prev), g); sys.exit(1)
            if prev is not None: n += 1
            prev = g
            while s.q == 1 and not s.L: s.step()
    lastL = bool(s.L)
print('map agrees with the exact run at %d consecutive marker configurations, last at step %d: %s' % (n, s.steps, [x for x in prev] if len(str(prev)) < 300 else [x.bit_length() for x in prev]))
