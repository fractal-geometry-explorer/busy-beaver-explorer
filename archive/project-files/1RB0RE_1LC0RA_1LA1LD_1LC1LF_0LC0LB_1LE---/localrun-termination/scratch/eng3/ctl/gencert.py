"""Build the epsilon-free certificate from post* (pdsL, K=8), merge equivalent states, and check it in Python the
way the Lean check will."""
import sys, json
from collections import defaultdict
import pdsL
K = 8
dfa = pdsL.SuffixDFA0(K)
inits = pdsL.initial_states(dfa)
word = ['1'] + list('10101010') + ['W']
auto = []; prev = 'S'
for i, a in enumerate(word):
    nxt = 'F' if i == len(word) - 1 else f's{i}'
    auto.append((prev, a, nxt)); prev = nxt
rel, exits, halts = pdsL.poststar(dfa, inits, 'B', auto)
eps = defaultdict(set); tr = defaultdict(set)
for (p, g, q) in rel:
    if g is None: eps[p].add(q)
    else: tr[p].add((g, q))
memo = {}
def ecl(x):
    if x in memo: return memo[x]
    S = {x}; fr = [x]
    while fr:
        y = fr.pop()
        for z in eps.get(y, ()):
            if z not in S: S.add(z); fr.append(z)
    memo[x] = S; return S
def edges(x):
    out = set()
    for y in ecl(x):
        for (g, z) in tr.get(y, ()):
            if g != 'W': out.add((g, z))
    return out
def bot(x):
    return any(g == 'W' for y in ecl(x) for (g, z) in tr.get(y, ()))
controls = sorted({p for (p, g, q) in rel if p[0] == 'c'}, key=str)
# reachable states from controls in eps-free automaton
seen = set(controls); fr = list(controls)
while fr:
    x = fr.pop()
    for (g, z) in edges(x):
        if z not in seen: seen.add(z); fr.append(z)
states = sorted(seen, key=str)
E = {x: frozenset(edges(x)) for x in states}
Bt = {x: bot(x) for x in states}
# partition refinement (bisimulation-like on NFA: merge states with identical successor-class sets)
cls = {x: (Bt[x],) for x in states}
while True:
    sig = {x: (Bt[x], frozenset((g, cls[z]) for (g, z) in E[x])) for x in states}
    ids = {}
    new = {x: ids.setdefault(sig[x], len(ids)) for x in states}
    if len(set(new.values())) == len(set(cls.values())):
        cls = new; break
    cls = new
nst = len(set(cls.values()))
edges_q = sorted({(cls[x], g == '1', cls[z]) for x in states for (g, z) in E[x]})
bots = sorted({cls[x] for x in states if Bt[x]})
ctl = sorted({(cls[p], p[2], tuple(c == '1' for c in p[1][::-1])) for p in controls})  # d nearest first
print('states', len(states), 'merged', nst, 'edges', len(edges_q), 'bot', len(bots), 'ctl', len(ctl))
json.dump({'edges': edges_q, 'bot': bots, 'ctl': ctl}, open('cert8.json', 'w'))
