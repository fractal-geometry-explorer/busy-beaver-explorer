# random lazy W: every gap >= GMIN chosen on demand. checks every round returns to restart(L0) with a grammatical W
import sys, random
from psim import *
TR, SEEDR, ROUNDS, GMIN = [int(x) for x in sys.argv[1:5]]
MODE = sys.argv[5] if len(sys.argv) > 5 else 'mix'
MAXITEMS = int(sys.argv[6]) if len(sys.argv) > 6 else 30
rng = random.Random(SEEDR)
S0 = first_restart(); L0 = [x[:] for x in S0.L]
def gap():
    u = rng.random()
    if MODE == 'small': return rng.randint(GMIN, 40)
    if u < 0.4: return rng.randint(GMIN, 40)
    if u < 0.7: return rng.randint(GMIN, 5000)
    if u < 0.9: return rng.randint(GMIN, 10**rng.randint(4, 12))
    return rng.randint(GMIN, 10**rng.randint(12, 40))
def need(S):
    # S.R empty: last explicit item was a marker or tail (tracked in S.last)
    last = getattr(S, 'last', 'tail')
    S.cnt = getattr(S,'cnt',0)+1
    if S.cnt > MAXITEMS and last == 'tail': S.lazy = False; return
    u = rng.random()
    if last == 'marker' and u < 0.3:
        S.R[0:0] = [x[:] for x in TAIL][::-1]; S.last = 'tail'
    elif last == 'tail' and u < 0.02:
        S.lazy = False
    else:
        S.R[0:0] = [[1, 6], [0, gap()]]; S.last = 'marker'
from collections import Counter
stat = Counter()
for t in range(TR):
    S = S0.copy(); S.lazy = True; S.need = need; S.last = 'tail'; S.cnt = 0
    out = []
    for r in range(ROUNDS):
        res = run_round(S, maxm=3*10**6)
        if res[0] != 'restart':
            out.append(res[0]); break
        if S.L != L0: out.append('Ldiff'); break
        pw, why = parseW(S.R[::-1])
        if pw is None: out.append(str(why)); break
        out.append('ok'); S.cnt = 0; S.lazy = True
    stat[tuple(out)] += 1
    if 'halt' in out or any(o not in ('ok', 'timeout') for o in out):
        print('BAD', t, out, flush=True)
print(stat)
