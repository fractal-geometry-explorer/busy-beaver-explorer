"""Search for a forward-closed regular language (one DFA over the whole one-sided configuration word) that
contains every start of the local run  W 0101 0101 [B 1] 1 T  (T = arbitrary binary word, then blanks)
and contains no configuration with the head on the wall W in a state other than C.

Word: <boundary letter> u <head letter> v ; boundary letter is W or H(q,W) (head on the wall = exit).
Usage: python3 ctlsat.py N [solver]
"""
import sys, itertools, time
from pysat.solvers import Solver
from pysat.card import CardEnc

TM = "1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---"
ST = "ABCDEF"
rules = {}
for qi, part in enumerate(TM.split('_')):
    for s in range(2):
        t = part[3 * s:3 * s + 3]
        if t[0] == '-':
            continue
        rules[(ST[qi], s)] = (int(t[0]), t[1], t[2])

N = int(sys.argv[1])
solvername = sys.argv[2] if len(sys.argv) > 2 else 'cadical153'
letters = ['0', '1', 'W'] + [f'{q}{s}' for q in ST for s in '01'] + [f'{q}W' for q in ST]
LI = {a: i for i, a in enumerate(letters)}
nv = [0]
def new():
    nv[0] += 1
    return nv[0]
DEAD, S0 = 0, 1
d = [[[new() for j in range(N)] for a in letters] for i in range(N)]
acc = [new() for i in range(N)]
pre = [new() for i in range(N)]
R = [[new() for k in range(N)] for j in range(N)]
reachI = [new() for i in range(N)]
cl = []
for i in range(N):
    for a in range(len(letters)):
        enc = CardEnc.equals(lits=d[i][a], bound=1, top_id=nv[0])
        nv[0] = max(nv[0], enc.nv)
        cl += enc.clauses
# dead state
cl.append([-acc[DEAD]])
for a in range(len(letters)):
    cl.append([d[DEAD][a][DEAD]])
for q in ST:
    if q != 'C':
        cl.append([d[S0][LI[q + 'W']][DEAD]])
# pre-head states: after W, closed under 0/1
for j in range(N):
    cl.append([-d[S0][LI['W']][j], pre[j]])
    for i in range(N):
        for b in '01':
            cl.append([-pre[i], -d[i][LI[b]][j], pre[j]])
# acceptance closed under appending 0 (for all states; harmless)
for j in range(N):
    for k in range(N):
        cl.append([-acc[j], -d[j][LI['0']][k], acc[k]])
# simulation
for j in range(N):
    cl.append([R[j][j]])
    cl.append([-R[j][j], -acc[j], acc[j]])
    for k in range(N):
        cl.append([-R[j][k], -acc[j], acc[k]])
        for b in '01':
            for j2 in range(N):
                for k2 in range(N):
                    cl.append([-R[j][k], -d[j][LI[b]][j2], -d[k][LI[b]][k2], R[j2][k2]])
# path variables for two-letter words
P = {}
def path(w):
    if w in P:
        return P[w]
    v = [[new() for j in range(N)] for i in range(N)]
    a, b = LI[w[0]], LI[w[1]]
    for i in range(N):
        for m in range(N):
            for j in range(N):
                cl.append([-d[i][a][m], -d[m][b][j], v[i][j]])
    P[w] = v
    return v
def closure(src, dst, onlyS0=False):
    ps, pd = path(src), path(dst)
    for i in range(N):
        if onlyS0 and i != S0:
            continue
        for j in range(N):
            for k in range(N):
                c = [-ps[i][j], -pd[i][k], R[j][k]]
                if not onlyS0:
                    c = [-pre[i]] + c
                cl.append(c)
for (q, s), (w, mv, q2) in rules.items():
    H = (q + str(s),)
    if mv == 'R':
        for y in '01':
            closure((q + str(s), y), (str(w), q2 + y))
    else:
        for a in '01':
            closure((a, q + str(s)), (q2 + a, str(w)))
        closure(('W', q + str(s)), (q2 + 'W', str(w)), onlyS0=True)
# initial set
init = ['W'] + list('01010101') + ['B1', '1']
cur = [None] * N  # state var chain
prev = {S0: True}
# chain variables x_t[i]: state after t letters
xs = [[new() for i in range(N)] for t in range(len(init) + 1)]
cl.append([xs[0][S0]])
for t, a in enumerate(init):
    for i in range(N):
        for j in range(N):
            cl.append([-xs[t][i], -d[i][LI[a]][j], xs[t + 1][j]])
for j in range(N):
    cl.append([-xs[-1][j], acc[j]])
    cl.append([-xs[-1][j], -d[j][LI['0']][0] if False else -xs[-1][j], acc[j]])
    for k in range(N):
        cl.append([-xs[-1][j], -d[j][LI['0']][k], reachI[k]])
    for k in range(N):
        for b in '01':
            cl.append([-reachI[j], -d[j][LI[b]][k], reachI[k]])
    cl.append([-reachI[j], acc[j]])
print(f'N={N} vars={nv[0]} clauses={len(cl)}', flush=True)
t0 = time.time()
with Solver(name=solvername, bootstrap_with=cl) as s:
    ok = s.solve()
    print('SAT' if ok else 'UNSAT', f'{time.time()-t0:.1f}s', flush=True)
    if ok:
        m = set(x for x in s.get_model() if x > 0)
        tab = {}
        for i in range(N):
            tab[i] = {letters[a]: next(j for j in range(N) if d[i][a][j] in m) for a in range(len(letters))}
        accs = [i for i in range(N) if acc[i] in m]
        import json
        out = {'N': N, 'delta': tab, 'acc': accs, 'letters': letters}
        json.dump(out, open(f'ctl_N{N}.json', 'w'))
        print('acc', accs)
        for i in range(N):
            print(i, tab[i])
