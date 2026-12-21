# adversarial: place markers where the counter is short in a descent (the TLone -> TDig transition), repeatedly
import sys, random
from psim import *
from collections import Counter
TR, SEEDR, MAXITEMS, NMAX = [int(x) for x in sys.argv[1:5]]
P_ADV = float(sys.argv[5]) if len(sys.argv) > 5 else 0.7
rng = random.Random(SEEDR)
S0 = first_restart(); L0 = [x[:] for x in S0.L]
BIG = 10**40
def probe(S):
    """S.R empty, lazy. simulate a huge gap; return list of (zeros consumed, n, tp) at RecTs"""
    P = S.copy(); P.lazy = False; P.R = [[0, BIG]]; P.need = None
    out = []; m0 = P.macro
    try:
        while P.macro - m0 < 400000:
            P.step()
            if P.s == 2 and P.h == 0:
                p = P.parse_rect()
                if p:
                    used = BIG - (P.R[-1][1] if P.R and P.R[-1][0] == 0 else 0)
                    n = len(p[0]) + 1
                    out.append((used, n, p[2]))
                    if n <= 2: break
    except Exception as e:
        pass
    return out
STATS = Counter()
def need(S):
    last = S.last; S.cnt += 1
    if S.cnt > MAXITEMS and last == 'tail': S.lazy = False; S.log.append('END'); return
    if last == 'marker' and rng.random() < 0.2:
        S.R[0:0] = [x[:] for x in TAIL][::-1]; S.last = 'tail'; S.log.append('T'); return
    g = None
    if rng.random() < P_ADV:
        pr = probe(S)
        # descent points: n decreasing from its max, n <= NMAX
        if pr:
            mx = max(n for _, n, _ in pr); imx = max(i for i, (_, n, _) in enumerate(pr) if n == mx)
            cand = [u for (u, n, tp) in pr[imx:] if n <= NMAX]
            if cand:
                g = rng.choice(cand) + rng.randint(1, 12); STATS['adv'] += 1
    if g is None: g = rng.randint(7, 3000)
    g = max(g, 7)
    S.R[0:0] = [[1, 6], [0, g]]; S.last = 'marker'; S.log.append(g)
TOPS = Counter(); EX = {}
def on_rect(S, p):
    word, d0, tp, zi = p
    if tp != 'L':
        # depth: count TDig-like buried things: print skeleton
        sk = ' '.join(('1^' if a else '0^') + (str(b) if b < 12 else 'B') for a, b in S.L[max(0, zi-12):zi][::-1])
        k = (tp, sk[:80])
        TOPS[k] += 1
        if k not in EX: EX[k] = fmt(word, d0, tp)
res = Counter()
for t in range(TR):
    S = S0.copy(); S.lazy = True; S.need = need; S.last = 'tail'; S.cnt = 0; S.log = []
    out = []
    for r in range(3):
        x = run_round(S, maxm=4*10**6, on_rect=on_rect)
        out.append(x[0])
        if x[0] != 'restart': break
        k = 0
        while S.L != L0 and k < 20 and x[0] == 'restart':
            if k == 0: print('  pseudo-restart L tail:', S.L[-16:], 'R head:', [(a, b if b < 10**6 else 'B') for a, b in S.R[::-1][:10]])
            x = run_round(S, maxm=4*10**6, on_rect=on_rect); k += 1
        if x[0] != 'restart': out.append(x[0]); break
        if S.L != L0: out.append('Ldiff'); break
        out.append('pseudo%d' % k)
        pw, why = parseW(S.R[::-1])
        if pw is None:
            out.append(str(why))
            print('  BAD W prefix:', [(a, b if b < 10**6 else b) for a, b in S.R[::-1][:30]])
            print('  choices so far:', S.log)
            for rr in range(3):
                y = run_round(S, maxm=4*10**6)
                print('  continue:', y, S.L == L0, parseW(S.R[::-1])[1])
                if y[0] != 'restart': break
            break
        S.cnt = 0; S.lazy = True
    res[tuple(out)] += 1
    print(t, out, flush=True)
print(res, STATS)
for k, v in TOPS.most_common(40): print(v, EX[k], '||', k[1])
