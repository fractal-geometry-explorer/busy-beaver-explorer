# log the "skeleton" of l0 (left of the counter base) at every RecT, under random lazy W
import sys, random
from psim import *
from collections import Counter
TR, SEEDR, ROUNDS, MAXITEMS = [int(x) for x in sys.argv[1:5]]
rng = random.Random(SEEDR)
S0 = first_restart(); L0 = [x[:] for x in S0.L]
def gap():
    u = rng.random()
    if u < 0.3: return rng.randint(7, 40)
    if u < 0.6: return rng.randint(7, 3000)
    return rng.randint(7, 10**rng.randint(4, 9))
def need(S):
    last = S.last; S.cnt += 1
    if S.cnt > MAXITEMS and last == 'tail': S.lazy = False; return
    if last == 'marker' and rng.random() < 0.3:
        S.R[0:0] = [x[:] for x in TAIL][::-1]; S.last = 'tail'
    else:
        S.R[0:0] = [[1, 6], [0, gap()]]; S.last = 'marker'
def sk(L, zi):
    out = []
    for a, b in L[max(0, zi-30):zi][::-1]:
        out.append(('1^' if a else '0^') + (str(b) if b < 12 else 'B'))
    return ' '.join(out)
SK = Counter(); EX = {}
def on_rect(S, p):
    word, d0, tp, zi = p
    k = (tp, sk(S.L, zi))
    SK[k] += 1
    if k not in EX: EX[k] = fmt(word, d0, tp)
res = Counter()
for t in range(TR):
    S = S0.copy(); S.lazy = True; S.need = need; S.last = 'tail'; S.cnt = 0
    for r in range(ROUNDS):
        x = run_round(S, maxm=5*10**6, on_rect=on_rect)
        res[x[0]] += 1
        if x[0] != 'restart' or S.L != L0: break
        S.cnt = 0; S.lazy = True
print(res)
for k, v in sorted(SK.items(), key=lambda kv: -kv[1])[:60]:
    print(v, k[0], EX[k], '||', k[1][:150])
print(len(SK), 'skeletons')
