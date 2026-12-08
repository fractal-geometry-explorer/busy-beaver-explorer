"""For perturbed starts (real front and tail, random body of BL tokens) follow the exact run phase by phase; for each
phase record M mod 64 (M = P-orbit length of the phase-start word) and the outcome (next phase / HALT).
usage: residue.py TRIALS BL NPH seed"""
import os, sys, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py'))
from clock import Hybrid, Clock, sci
M_ = "1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE"
TR, BL, NPH = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); random.seed(int(sys.argv[4]))
c = Clock(M_)
s = lambda x: ''.join(map(str, x))
def orbit(W):
    cur = bytes(W); k = 0
    while c.Q(k, cur)[0] != 'abn': k += 1
    M = 0
    for j in range(k, -1, -1):
        r = c.Q(j, cur)
        if r[0] != 'abn': cur = (r[0] + cur[r[1]:]).rstrip(b'\0'); M += 1 << j
    return M, cur
def split(W):
    x = s(W); i = x.find('00'); i = i if i >= 0 else len(x)
    return x[:i].split('0'), x[i:]
starts = [W for t, L, W in Hybrid(M_).visits(10 ** 24) if t != 'HALT' and L == 1 and len(W) >= 120]
dist = []
for W in starts:
    tk, rest = split(W); dist += [len(y) for y in tk[6:-8]]
from collections import Counter
tab = Counter(); res64 = {r: [0, 0] for r in range(64)}; feats = []
for n in range(TR):
    W0 = random.choice(starts); tk, rest = split(W0)
    body = ['1' * random.choice(dist) for _ in range(random.randint(max(1, BL // 2), BL))]
    W = bytes(int(ch) for ch in '0'.join(tk[:6] + body + tk[-8:]) + rest)
    h = Hybrid(M_, size=1 << 16); p = h.pos
    h.tp[p:p + 3] = bytes([0, 1, 0]); h.tp[p + 3:p + 3 + len(W)] = W
    h.st = 4; h.lo = p; h.hi = p + 2 + len(W)
    cur = W; prevL = None; nph = 0
    Mcur, Wm = orbit(cur)
    for t, L, W2 in h.visits(10 ** 400):
        if t == 'HALT':
            tab[(Mcur % 8, 'HALT')] += 1; print('HALT trial', n, 'M mod 64', Mcur % 64, flush=True); break
        if prevL is not None and L != prevL + 2:
            tab[(Mcur % 8, 'L=1' if L == 1 else 'L=other')] += 1
            if L == 1: res64[Mcur % 64][0] += 1
            else: res64[Mcur % 64][1] += 1; feats.append((Mcur % 256, s(Wm)[:40], s(W2)[:40], L))
            nph += 1
            if nph >= NPH: break
            Mcur, Wm = orbit(W2)
        prevL = L
print(sorted(tab.items()))
print('M mod 64 with unusual ends:', {r: v for r, v in res64.items() if v[1]})
for f in feats[:40]: print('  unusual: M mod 256', f[0], 'W_M front', f[1], '-> L', f[3], 'next W', f[2])
