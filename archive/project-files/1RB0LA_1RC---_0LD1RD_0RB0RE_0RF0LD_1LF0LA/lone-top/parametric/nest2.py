# adversarial markers allowed only where the counter has >= K digits (also inside descents), or after the round's restart.
# Logs, for every round, the digit count at each marker arrival (n increases by one at a RecT), to see whether the
# machine's own new packets keep the condition.
import sys, random
from psim import *
from collections import Counter
TR, SEEDR, MAXITEMS, K, ROUNDS = [int(x) for x in sys.argv[1:6]]
rng = random.Random(SEEDR)
S0 = first_restart(); L0 = [x[:] for x in S0.L]
BIG = 10**60
def probe(S):
    P = S.copy(); P.lazy = False; P.R = [[0, BIG]]; P.need = None
    out = []; m0 = P.macro; lastn = getattr(S, 'curn', 3)
    try:
        while P.macro - m0 < 600000:
            P.step()
            if P.s == 2 and P.h == 0:
                p = P.parse_rect()
                if p:
                    used = BIG - (P.R[-1][1] if P.R and P.R[-1][0] == 0 else 0)
                    n = len(p[0]) + 1
                    if lastn < 3 and n == 3 and P.L == L0:
                        out.append((used, 'restart')); break
                    out.append((used, n)); lastn = n
    except Exception as e:
        pass
    return out
STATS = Counter()
def need(S):
    last = S.last; S.cnt += 1
    if S.cnt > MAXITEMS and last == 'tail': S.lazy = False; S.log.append('END'); return
    if last == 'marker' and rng.random() < 0.2:
        S.R[0:0] = [x[:] for x in TAIL][::-1]; S.last = 'tail'; S.log.append('T'); return
    pr = probe(S)
    cand = [u for (u, n) in pr if n != 'restart' and n >= K]
    rs = [u for (u, n) in pr if n == 'restart']
    u = rng.random()
    if rs and u < 0.15:
        g = rs[0] + rng.randint(1, 10**rng.randint(1, 8)); STATS['post'] += 1
    elif cand:
        # choose a probe point (often a late one: inside descents) and an offset up to the next probe point
        i = rng.randrange(len(cand)) if rng.random() < 0.5 else len(cand) - 1 - min(len(cand) - 1, int(rng.expovariate(0.3)))
        g = cand[i] + rng.randint(1, 16); STATS['adv'] += 1
    else:
        g = rng.randint(7, 3000); STATS['rnd'] += 1
    g = max(g, 7)
    S.R[0:0] = [[1, 6], [0, g]]; S.last = 'marker'; S.log.append(g)
ARR = Counter()
def on_rect(S, p):
    n = len(p[0]) + 1
    prev = getattr(S, 'curn', 3)
    if n == prev + 1 and prev >= 1: ARR[(S.rnd, prev)] += 1
    S.curn = n
res = Counter(); bad = []
for t in range(TR):
    S = S0.copy(); S.lazy = True; S.need = need; S.last = 'tail'; S.cnt = 0; S.log = []; S.curn = 3
    out = []
    for r in range(ROUNDS):
        S.rnd = min(r, 1)
        x = run_round(S, maxm=6*10**6, on_rect=on_rect)
        k = 0
        while x[0] == 'restart' and S.L != L0 and k < 30:
            x = run_round(S, maxm=6*10**6, on_rect=on_rect); k += 1
        out.append(x[0])
        if x[0] != 'restart' or S.L != L0: break
        pw, why = parseW(S.R[::-1])
        if pw is None: out.append(str(why)); break
        S.cnt = 0; S.lazy = True; S.curn = 3
    res[tuple(out)] += 1
    if out[-1] != 'restart': bad.append((t, out, S.log)); print('BAD', t, out, S.log, flush=True)
print(res, STATS)
print('marker arrivals (round0 adversary / later rounds, digit count):', sorted(ARR.items()))
