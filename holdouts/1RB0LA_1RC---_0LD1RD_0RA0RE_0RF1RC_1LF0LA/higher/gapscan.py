#!/usr/bin/env python3
"""Scan right sides of the restart tape L0 C> r for halts, with the jump simulator (build: g++ -O2 -o sim2 sim2.cpp).

  gapscan.py one LO HI [MACROS]         r = 0^g 1^6, g = LO..HI
  gapscan.py two ALO AHI BMAX [MACROS]  r = 0^a 1^6 0^b 1^6, a = ALO..AHI, b = 1..BMAX (b = 0: r = 0^a 1^12)
  gapscan.py real LO HI [MACROS]        the real restart of macro step 13,213 with its first gap set to LO..HI

Prints one line per halting right side.  Results (300,000 / 200,000 / 400,000 macro steps per right side):
  one 1 6000:        g = 16, 23, 3994, 4001
  two 3890 4010 90:  gapscan_two_marks.txt (223 pairs; 182 of them have a = 3994 or 4001)
  real 1 4000:       g = 16, 23, 3487, 3994
Halts found here are checked by plain simulation in anygaps_cex.py.
"""
import subprocess, sys, os
from concurrent.futures import ThreadPoolExecutor
from anygaps_cex import TM, L0, REAL
SIM = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sim2')
def halts(r, macros):
    out = subprocess.run([SIM, TM, str(macros), '', L0, r], capture_output=True, text=True).stdout.strip().split('\n')[-1]
    return out if out.startswith(('HALT', 'runaway')) else None
mode = sys.argv[1]
if mode == 'one':
    lo, hi = int(sys.argv[2]), int(sys.argv[3]); macros = int(sys.argv[4]) if len(sys.argv) > 4 else 300000
    jobs = [((g,), f'0^{g} 1^6') for g in range(lo, hi + 1)]
elif mode == 'two':
    alo, ahi, bmax = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); macros = int(sys.argv[5]) if len(sys.argv) > 5 else 200000
    jobs = [((a, b), f'0^{a} 1^6 0^{b} 1^6' if b else f'0^{a} 1^12') for a in range(alo, ahi + 1) for b in range(bmax + 1)]
else:
    lo, hi = int(sys.argv[2]), int(sys.argv[3]); macros = int(sys.argv[4]) if len(sys.argv) > 4 else 400000
    jobs = [((g,), REAL.replace('0^1257 ', f'0^{g} ', 1)) for g in range(lo, hi + 1)]
with ThreadPoolExecutor(os.cpu_count()) as ex:
    for (key, r), res in zip(jobs, ex.map(lambda j: halts(j[1], macros), jobs)):
        if res:
            print(*key, res, flush=True)
