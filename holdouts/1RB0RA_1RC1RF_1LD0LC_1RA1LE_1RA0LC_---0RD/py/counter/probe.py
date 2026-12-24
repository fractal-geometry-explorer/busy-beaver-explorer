#!/usr/bin/env python3
"""Replay one counter overflow of 1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD from a made-up tape in the usual form.

usage: probe.py WIDTH [FROZEN=150] [TERNARY_DIGITS=4] [BELOW=0]
The tape has a counter of WIDTH digits whose count Q is BELOW under its largest value, a frozen block of FROZEN copies
of 1101, TERNARY_DIGITS copies of 1110 and 30 copies of 1101 on the right. Prints the tape at the next 6 sweeps and
the deepest block of the frozen block at which the head turned back during the first of them.
build: gcc -O3 -o gsim gsim.c
"""
import os, re, subprocess, sys
from hybrid import build, parse, HERE
k = int(sys.argv[1]); F = int(sys.argv[2]) if len(sys.argv) > 2 else 150
j = int(sys.argv[3]) if len(sys.argv) > 3 else 4; d = int(sys.argv[4]) if len(sys.argv) > 4 else 0
t = build(dict(L='', k=k, Q=2 ** (k + 2) - 1 - d, F=F, j=j, n=30))
fa = 6 * k + 15
env = dict(RAW='1', FA=str(fa), FB=str(fa + 4 * F))
for i in range(6):
    out = subprocess.run([os.path.join(HERE, 'gsim'), t[:-1] + '111^0', 'C', '400000000000', '1'], capture_output=True, text=True, env=env).stdout.strip().split('\n')
    p = out[0].split()
    if p[0] in ('HALT', 'TIMEOUT'): print(out[0][:300]); break
    t = p[2]; s = parse(t)
    print('sweep', i + 1, 'steps', p[0], out[1] if i == 0 and len(out) > 1 else '', '|',
          (('L' if s['L'] else '-'), 'width', s['k'], 'Q', s['Q'], 'frozen', s['F'], 'ternary digits', s['j'], 'right', s['n']) if s
          else 'other form: ' + re.sub(r'(1101){8,}', lambda m: '[1101^%d]' % (len(m.group(0)) // 4), t))
    env = dict(RAW='1')
