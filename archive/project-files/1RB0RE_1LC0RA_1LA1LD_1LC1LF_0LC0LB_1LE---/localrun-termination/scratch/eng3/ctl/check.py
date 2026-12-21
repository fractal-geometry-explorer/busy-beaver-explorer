"""Independent check of a post* certificate: the automaton is saturated (closed under every TM step), accepts all
starts, and the only wall exits are in state C."""
import sys, json
from collections import defaultdict
import pdsL
k = int(sys.argv[1])
dfa = pdsL.SuffixDFA0(k)
inits = pdsL.initial_states(dfa)
word = ['1'] + list('10101010') + ['W']
auto = []; prev = 'S'
for i, a in enumerate(word):
    nxt = 'F' if i == len(word) - 1 else f's{i}'
    auto.append((prev, a, nxt)); prev = nxt
rel, exits, halts = pdsL.poststar(dfa, inits, 'B', auto)
# --- independent part: only uses rel
eps = defaultdict(set); tr = defaultdict(set)
for (p, g, q) in rel:
    (eps if g is None else tr)[p].add((g, q) if g is not None else q)
def eclose(x):
    S = {x}; fr = [x]
    while fr:
        y = fr.pop()
        for z in eps.get(y, ()):
            if z not in S: S.add(z); fr.append(z)
    return S
def steps(x, g):  # states after reading g from x (eps before and after)
    out = set()
    for y in eclose(x):
        for (h, z) in tr.get(y, ()):
            if h == g: out |= eclose(z)
    return out
def acc(x, w):
    S = eclose(x)
    for a in w: S = set().union(*[steps(y, a) for y in S]) if S else set()
    return S
ok = True
# starts
for d0 in inits:
    if 'F' not in acc(('c', d0, 'B'), word): ok = False; print('start not accepted', d0)
controls = {p for (p, g, q) in rel if p[0] == 'c'}
nchk = 0
for p in controls:
    _, d, q = p
    for g in '01W':
        X = steps(p, g)
        if not X: continue
        if g == 'W':
            if q != 'C': ok = False; print('bad exit', p)
            continue
        r = pdsL.RULES.get((q, g))
        if r is None: continue
        w, mv, q2 = r
        if mv == 'L':
            p2 = ('c', dfa.delta(d, w), q2)
            E = eclose(p2)
            for x in X:
                nchk += 1
                if x not in E and not (eclose(x) <= E):
                    # need L(x) subset of L(p2): sufficient: x reachable by eps from p2
                    ok = False; print('pop not closed', p, g, x); break
        else:
            for d1, a in dfa.pre(d):
                p2 = ('c', d1, q2)
                Y = set().union(*[steps(y, w) for y in steps(p2, a)]) if steps(p2, a) else set()
                for x in X:
                    nchk += 1
                    if x not in Y:
                        ok = False; print('push not closed', p, g, x); break
print('checks', nchk, 'OK' if ok else 'FAIL')
