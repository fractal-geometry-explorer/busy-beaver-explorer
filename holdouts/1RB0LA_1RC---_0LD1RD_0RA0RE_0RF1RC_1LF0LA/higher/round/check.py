#!/usr/bin/env python3
"""Check the round model of 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA against the jump simulator.

Build first:  g++ -O2 -o higher/round/sim2 higher/sim2.cpp
The simulator runs N macro steps from blank tape (default 3e8, about a minute, 30 restarts); for every pair of
consecutive restarts the model (hyb.cycle) must turn the right side of one into the right side of the next.
Cycles 2, 6 and 14 are merges with the main counter's remains; the rest are computed by the value model alone."""
import sys, time
from h import *
import hyb
N = int(float(sys.argv[1])) if len(sys.argv) > 1 else 3 * 10**8
import subprocess
out = subprocess.run([os.path.join(HERE, 'sim2'), TM, str(N), 'rx'], capture_output=True, text=True).stdout.split('\n')
lines = [l for l in out if l.startswith('RESTART')]
def true_r(l):
    g = parse(l.split(' R: ')[1]); g[0][1] += 1; return g   # the simulator prints R without the head cell
bad = 0; hows = {}
for k in range(2, len(lines)):
    info = {}; t0 = time.time()
    try: r2, how = hyb.cycle(true_r(lines[k - 1]), info)
    except Exception as e: print('cycle', k, 'FAIL', repr(e)); bad += 1; continue
    ok = r2 == true_r(lines[k]); bad += not ok; hows[how] = hows.get(how, 0) + 1
    print('cycle', k, how, 'match' if ok else 'MISMATCH', '%.1fs' % (time.time() - t0), flush=True)
print('restarts', len(lines), 'cycles checked', len(lines) - 2, hows, 'ALL MATCH' if not bad else '%d BAD' % bad)
sys.exit(1 if bad else 0)
