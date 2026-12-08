"""M (P-orbit length) and the front of W_M for each phase start word given on stdin lines 'START t L n W'
or for the phases of the run from E> 0 1 0 W (argv[1]=W)."""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py'))
from clock import Clock
c = Clock("1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE")
s = lambda x: ''.join(map(str, x))
def orbit(W):
    cur = bytes(W); k = 0
    while c.Q(k, cur)[0] != 'abn': k += 1
    M = 0
    for j in range(k, -1, -1):
        r = c.Q(j, cur)
        if r[0] != 'abn': cur = (r[0] + cur[r[1]:]).rstrip(b'\0'); M += 1 << j
    return M, cur
for line in sys.stdin:
    x = line.split()
    if not x or x[0] != 'START' or len(x) < 5: continue
    W = bytes(int(ch) for ch in x[-1])
    M, WM = orbit(W)
    print(x[1], 'L', x[3] if len(x) > 5 else x[2], 'M mod 8 =', M % 8, 'mod 64 =', M % 64, 'K =', M.bit_length(), ' W front', s(W)[:24], ' W_M front', s(WM)[:30])
