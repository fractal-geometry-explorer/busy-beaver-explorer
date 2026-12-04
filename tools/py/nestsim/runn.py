import sys, time, math
from nestrule import *
from nest import parse
tm = sys.argv[1]; T = float(sys.argv[2])
s = RNest(tm)
t0 = time.time(); last = 0
while time.time() - t0 < T and s.halted is None and s.nonhalt is None:
    s.run(s.nmacro + 20000)
    if time.time() - last > T / 6:
        last = time.time()
        print('%5.0fs macro %d log10 %.2f words %d memo %d jumps %d rules %d |L| %d |R| %d' % (time.time() - t0, s.nmacro, math.log10(max(s.steps, 1)), len(s.words), len(s.memo), s.njumps, s.nrules, len(s.L), len(s.R)), flush=True)
print('END', tm, s.nmacro, '%.2f' % math.log10(max(s.steps, 1)), s.halted, s.nonhalt)
if len(sys.argv) > 3: print(s.show()[:3000])
