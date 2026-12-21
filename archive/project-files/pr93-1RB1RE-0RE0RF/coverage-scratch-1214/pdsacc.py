import sys
from collections import defaultdict
from pdsW import run
def accepts(rel, ctrl, word):
    eps = defaultdict(set); tr = defaultdict(set)
    for (p, g, q) in rel:
        (eps if g is None else tr)[p].add((g, q) if g is not None else q)
    def cl(S):
        S = set(S); fr = list(S)
        while fr:
            x = fr.pop()
            for y in eps.get(x, ()):
                if y not in S: S.add(y); fr.append(y)
        return S
    S = cl({ctrl})
    for a in word:
        S = cl({q for x in S for (g, q) in tr.get(x, ()) if g == a})
    return 'F' in S
rrx = open(sys.argv[1]).read(); k = int(sys.argv[2])
rel, halts, F = run(rrx, k, '10', '1100100', 'B')
ctrls = {p for (p, g, q) in rel if p[0] == 'c'}
for word in sys.argv[3:]:
    res = sorted((c[2], c[1][0][::-1], c[1][1]) for c in ctrls if accepts(rel, c, word + 'W'))
    print('stack', word, len(res))
    agg = defaultdict(set)
    for (q, w, s) in res: agg[(q, w)].add(s)
    for k2 in sorted(agg): print('   ', k2, sorted(agg[k2]))
