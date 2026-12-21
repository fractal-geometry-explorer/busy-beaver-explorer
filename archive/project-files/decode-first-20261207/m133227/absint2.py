# Same as absint.py, but (a) starts from the orbit's state after event START and (b) treats the first counter of
# A_pos/A_zero (and of B, which feeds it) as never small: this isolates the parity part of the halting question.
import sys
from itertools import product
from dm import nxt, fast
K=int(sys.argv[1]); M=int(sys.argv[2]); START=int(sys.argv[3]); BIG=sys.argv[4].split(',') if len(sys.argv)>4 else ['A_pos','A_zero']
def absv(v): return ('e',v) if v<K else ('b',v%M)
def abst(s):
    r=[s[0]]
    for i,v in enumerate(s[1:]):
        if i==0 and s[0] in BIG: r.append(('b',v%M))
        else: r.append(absv(v))
    return tuple(r)
def reps2(av):
    if av[0]=='e': return [av[1]]
    return [v for v in range(K,K+2*M+12) if v%M==av[1]]
def succ(As):
    out=set()
    for c in product(*[reps2(a) for a in As[1:]]):
        n=nxt((As[0],)+c); out.add(None if n is None else abst(n))
    return out
s=('D0',0,0,4)
for i in range(START): s=fast(s)
start=abst(s); seen={start}; todo=[start]; par={start:None}
while todo:
    s=todo.pop()
    for n in succ(s):
        if n is None:
            path=[s]
            while par[path[-1]] is not None: path.append(par[path[-1]])
            print("HALT reachable; path length",len(path)); print(list(reversed(path))[-10:]); sys.exit()
        if n not in seen: seen.add(n); par[n]=s; todo.append(n)
print("closed: no halt; abstract states",len(seen))
from collections import defaultdict
P=defaultdict(set)
for s in seen:
    P[s[0]].add(tuple((v[1]%2) for v in s[1:]))
for t in sorted(P): print(t, sorted(P[t]))
