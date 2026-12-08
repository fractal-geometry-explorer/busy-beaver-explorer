"""Exact dynamics from perturbed starts, for 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE.
Take a real phase-start word, replace its body (tokens FRONT .. -TAILT before the first '00') by random odd runs,
put the machine at the visit  E> 0 1 0 W  and run the exact accelerated simulator (clock.Hybrid) for NPH phases.
Reports halts.  usage: exactnoisy.py LOG10 TRIALS NPH [seed] [bodylen] [maxlog10steps]"""
import os, sys, random, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py'))
from clock import Hybrid, sci
LOG = int(sys.argv[1]); TR = int(sys.argv[2]); NPH = int(sys.argv[3]); random.seed(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
BL = int(sys.argv[5]) if len(sys.argv) > 5 else 40
MAXT = 10 ** (int(sys.argv[6]) if len(sys.argv) > 6 else 400)
FRONT, TAILT = 6, 8
M = "1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE"
s = lambda x: ''.join(map(str, x))
def split(W):
    x = s(W); i = x.find('00'); i = i if i >= 0 else len(x)
    return x[:i].split('0'), x[i:]
starts = [W for t, L, W in Hybrid(M).visits(10 ** LOG) if t != 'HALT' and L == 1 and len(W) >= 120]
dist = []
for W in starts:
    tk, rest = split(W); dist += [len(y) for y in tk[FRONT:-TAILT]]
def at_visit(W):
    h = Hybrid(M, size=1 << 16)
    p = h.pos
    h.tp[p] = 0; h.tp[p + 1] = 1; h.tp[p + 2] = 0
    for i, b in enumerate(W): h.tp[p + 3 + i] = b
    h.st = 4; h.lo = p; h.hi = p + 2 + len(W)
    return h
tally = {}; t0 = time.time()
for n in range(TR):
    W0 = random.choice(starts); tk, rest = split(W0)
    body = ['1' * random.choice(dist) for _ in range(random.randint(BL // 2, BL))]
    W = bytes(int(ch) for ch in '0'.join(tk[:FRONT] + body + tk[-TAILT:]) + rest)
    h = at_visit(W)
    nph = 0; prevL = None; res = 'limit'
    for t, L, W2 in h.visits(MAXT):
        if t == 'HALT': res = 'HALT'; break
        if L == 1 and prevL is not None:
            nph += 1
            if nph >= NPH: res = 'ok'; break
        prevL = L
    key = res
    print('trial', n, res, 'phases', nph, 'step', sci(h.t), 'len0', len(W), flush=True)
    tally[key] = tally.get(key, 0) + 1
    if res == 'HALT':
        print('HALT trial', n, 'after', nph, 'phases, step', sci(h.t), 'start body', s(W)[:200], flush=True)
print(tally, '%.0fs' % (time.time() - t0))
