# Abstract interpretation of DeepMind's map: each counter -> (exact value if < K, else ('big', v mod M)).
# Explores all abstract states reachable from start; reports whether a halting state (next = None) is reachable.
import sys
from itertools import product
from dm import nxt
K=int(sys.argv[1]); M=int(sys.argv[2])
# concretize: an abstract value -> list of representative concrete values that cover all behaviours of nxt.
# nxt only compares counters with numbers < K0 (<=4) and does +-small and m+2q+3; using representatives
# v in {K..K+M*?}: for big values pick reps r >= K+6 with each residue: enough since nxt subtracts at most 3.
def reps(av):
    if av[0]=='e': return [av[1]]
    r=av[1]; base=K+12; v=base+((r-base)%M); return [v]
def absv(v):
    return ('e',v) if v<K else ('b',v%M)
def concs(s):
    return [ (s[0],)+tuple(c) for c in product(*[reps(a) for a in s[1:]]) ]
def abst(s): return (s[0],)+tuple(absv(v) for v in s[1:])
# Problem: a big value minus 1..3 may become < K. Handle by also allowing big reps near K: if a concrete result
# came from a big rep and lands >= K, also consider the result could be exactly K-1.. (i.e. the big was K..K+2).
def succ(As):
    out=set()
    # enumerate concrete reps including "small big" values K..K+M+3 for big counters
    def reps2(av):
        if av[0]=='e': return [av[1]]
        return [v for v in range(K,K+2*M+12) if v%M==av[1]]
    for c in product(*[reps2(a) for a in As[1:]]):
        s=(As[0],)+c; n=nxt(s)
        out.add(None if n is None else abst(n))
    return out
start=abst(('D0',0,0,4)); seen={start}; todo=[start]; par={start:None}
while todo:
    s=todo.pop()
    for n in succ(s):
        if n is None:
            print("HALT reachable from",s); path=[s]
            while par[path[-1]] is not None: path.append(par[path[-1]])
            print("path length",len(path)); 
            for p in reversed(path[-0:]): pass
            print(list(reversed(path))[-12:]); sys.exit()
        if n not in seen: seen.add(n); par[n]=s; todo.append(n)
print("closed: no halt; abstract states",len(seen))
