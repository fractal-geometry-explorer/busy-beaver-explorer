"""Noisy phase dynamics for 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE: start from a real phase-start word whose
body (tokens FRONT .. -TAILT, before the first '00') is replaced by random odd runs; then repeat for NPH phases:
P-orbit to its end (exact, by the memoized P^(2^k)), phase end with a RANDOM stack and level, new start word.
Checks: no halt, new phase starts with block 1^1, body (tokens FRONT..-TAILT) all odd.
usage: noisy.py LOG10 TRIALS NPH [seed] [bodylen]"""
import os, sys, random, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py'))
from clock import Hybrid, Clock
LOG = int(sys.argv[1]); TR = int(sys.argv[2]); NPH = int(sys.argv[3]); random.seed(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
BL = int(sys.argv[5]) if len(sys.argv) > 5 else 40
FRONT, TAILT = 6, 8
M = "1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE"
c = Clock(M); T = c.T
ns = dict(c=c, T=T)
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'closure.py')).read()
exec(src[src.index('A, B, C, D, E, F = range(6)'):src.index('# ---- samples')], ns)
phase_end = ns['phase_end']
s = lambda x: ''.join(map(str, x))
def split(W):
    x = s(W); i = x.find('00'); i = i if i >= 0 else len(x)
    return x[:i].split('0'), x[i:]
def orbit_end(W):
    cur = bytes(W); k = 0
    while c.Q(k, cur)[0] != 'abn':
        k += 1
        if k > 400: return None, k
    for j in range(k, -1, -1):
        r = c.Q(j, cur)
        if r[0] != 'abn': cur = (r[0] + cur[r[1]:]).rstrip(b'\0')
    return cur, k
starts = [W for t, L, W in Hybrid(M).visits(10 ** LOG) if t != 'HALT' and L == 1 and len(W) >= 120]
dist = []
for W in starts:
    tk, rest = split(W); dist += [len(y) for y in tk[FRONT:-TAILT]]
print(len(starts), 'real starts; body tokens', {k: dist.count(k) for k in sorted(set(dist))})
tally = {}; halts = []
t0 = time.time()
for n in range(TR):
    W0 = random.choice(starts); tk, rest = split(W0)
    body = ['1' * random.choice(dist) for _ in range(random.randint(BL // 2, BL))]
    W = bytes(int(ch) for ch in '0'.join(tk[:FRONT] + body + tk[-TAILT:]) + rest)
    hist = []
    for ph in range(NPH):
        WM, K = orbit_end(W)
        if WM is None: hist.append('noend'); break
        stack = bytes([1, 0, 0, 0]) + b''.join(random.choice([b'\0\0', b'\1\0']) for _ in range(K + random.randint(-2, 2)))
        jj = random.randint(0, 3); e = phase_end(stack, jj, WM)
        if e[0] == 'halt':
            # which ingredient? retry the same W_M with 40 other random stacks/levels
            nh = 0
            for _ in range(40):
                st2 = bytes([1, 0, 0, 0]) + b''.join(random.choice([b'\0\0', b'\1\0']) for _ in range(K))
                if phase_end(st2, random.randint(0, 3), WM)[0] == 'halt': nh += 1
            print('HALT trial', n, 'phase', ph, 'K', K, 'same W_M halts with', nh, '/40 other stacks; stack', s(stack), 'W_M', s(WM)[:160], '...', s(WM)[-50:])
            halts.append((W, WM, stack))
            print('   start word of that phase:', s(W))
            print('   W_M full:', s(WM))
            import pickle; pickle.dump(halts, open('noisy_halts.pkl', 'wb'))
        if e[0] != 'visit': hist.append(e[0]); break
        if e[1] != 1: hist.append('L=%d' % e[1]); break
        W = e[2]; tk, rest = split(W)
        ev = [len(tk) - i for i, y in enumerate(tk) if len(y) % 2 == 0 and FRONT <= i]
        if any(d > TAILT for d in ev): hist.append('evenbody@-' + ','.join(map(str, ev))); break
        hist.append('ok')
    key = ','.join(hist); tally[key] = tally.get(key, 0) + 1
    if hist[-1] != 'ok' and tally[key] <= 2: print('trial', n, key, 'last W', s(W)[:200])
print(tally, '%.0fs' % (time.time() - t0))
