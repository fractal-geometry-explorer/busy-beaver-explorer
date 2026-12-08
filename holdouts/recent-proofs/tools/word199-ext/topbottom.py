"""Real run of 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE: per phase, M (P-orbit length): its top bits and the low bits
of the next phase's M.  Reads phase starts from phases_131953_1e100.txt."""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py'))
from clock import Clock
c = Clock("1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE")
def orbit(W):
    cur = bytes(W); k = 0
    while c.Q(k, cur)[0] != 'abn': k += 1
    M = 0
    for j in range(k, -1, -1):
        r = c.Q(j, cur)
        if r[0] != 'abn': cur = (r[0] + cur[r[1]:]).rstrip(b'\0'); M += 1 << j
    return M
Ms = []
for l in open((sys.argv[1] if len(sys.argv) > 1 else 'phases_131953_1e100.txt')):
    x = l.split()
    if x[0] == 'START' and len(x) > 4: Ms.append((x[1], orbit(bytes(int(ch) for ch in x[4]))))
for (t, M) in Ms:
    b = bin(M)[2:]
    print(f"{t:>10} K={len(b):4d} top16={b[:16]:16s} low16={b[-16:]:>16s} M mod 8={M%8}")
