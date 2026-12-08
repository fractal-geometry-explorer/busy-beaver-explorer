"""For 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE: take real orbit-end words W_M (counter exhausted; P abnormal on
them), keep the first FRONT tokens and everything from the first '00' on (the tail), replace the body tokens
between them by random odd runs (drawn from the real body distribution), and run (a) the abnormal P-step check and
(b) the phase end with a random stack.  Reports halts and whether P is still abnormal.
usage: bodymut.py LOG10 TRIALS FRONT [seed]"""
import os, sys, random
sys.argv_saved = sys.argv
ODD = 1; LOG = int(sys.argv[1]); TR = int(sys.argv[2]); FRONT = int(sys.argv[3]); random.seed(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py'))
from clock import Hybrid, Clock
import importlib.util
M = "1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE"
c = Clock(M); T = c.T
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'closure.py')).read()
ns = {}
# reuse pstep / phase_end from closure.py
ns.update(c=c, T=T); exec(src[src.index('A, B, C, D, E, F = range(6)'):src.index('# ---- samples')], ns)
pstep, phase_end = ns['pstep'], ns['phase_end']
def orbit_end(W):
    cur = bytes(W); k = 0
    while c.Q(k, cur)[0] != 'abn': k += 1
    for j in range(k, -1, -1):
        r = c.Q(j, cur)
        if r[0] != 'abn': cur = (r[0] + cur[r[1]:]).rstrip(b'\0')
    return cur
s = lambda x: ''.join(map(str, x))
ends = []
for t, L, W in Hybrid(M).visits(10 ** LOG):
    if t == 'HALT': break
    if L == 1 and len(W) >= 100: ends.append(orbit_end(W))
print(len(ends), 'real orbit ends')
dist = []
for WM in ends:
    x = s(WM); i = x.find('00'); body = x[:i if i >= 0 else len(x)]
    dist += [len(y) for y in body.split('0')[FRONT:-2] if len(y) % 2 == ODD]
print('body token counts:', {k: dist.count(k) for k in sorted(set(dist))})
res = {}
for n in range(TR):
    WM = random.choice(ends); x = s(WM)
    i = x.find('00'); i = i if i >= 0 else len(x)
    tk = x[:i].split('0')
    nb = len(tk) - FRONT - 2
    newb = [random.choice(dist) for _ in range(max(1, nb + random.randint(-5, 5)))]
    y = '0'.join(tk[:FRONT] + ['1' * v for v in newb] + tk[-2:]) + x[i:]
    W = bytes(int(ch) for ch in y)
    r = pstep(W)
    key = 'P ' + r[0]
    if r[0] not in ('ok', 'abn'): print(key, ':', y[:260])
    if r[0] == 'abn':
        stack = bytes([1, 0, 0, 0]) + b''.join(random.choice([b'\0\0', b'\1\0']) for _ in range(random.randint(2, 40)))
        e = phase_end(stack, random.randint(0, 4), W)
        key += ' / end ' + e[0] + ('' if e[0] != 'visit' else ' L=%d' % e[1])
        if not (e[0] == 'visit' and e[1] == 1) and res.get(key, 0) < 2: print(key, ':', y[:260], '...', y[-40:])
    res[key] = res.get(key, 0) + 1
print(res)
