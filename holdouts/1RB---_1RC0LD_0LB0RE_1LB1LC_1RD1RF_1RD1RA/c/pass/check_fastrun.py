#!/usr/bin/env python3
"""Compare fastrun.cpp with the plain simulator of fast_run.py: random standard tapes, 1 to 6 passes each.
usage: python3 check_fastrun.py [TAPES] [SEED]   (needs ./fastrun: g++ -O2 -march=native -o fastrun fastrun.cpp -lgmp)"""
import subprocess
import sys

from fast_run import direct

n, seed = (sys.argv[1:] + ['2000', '1'][len(sys.argv) - 1:])[:2]
lines = subprocess.run(['./fastrun', 'test', n, seed], capture_output=True, text=True, check=True).stdout.splitlines()
bad = 0
for line in lines:
    tape, passes, end = line.split(' ')
    bad += direct([(tape, 1)], int(passes)) != (end if end == 'HALT' else end.rstrip('0'))
print(len(lines), 'tapes,', bad, 'different')
sys.exit(bad > 0)
