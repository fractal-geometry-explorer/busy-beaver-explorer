from mutlib import *
from collections import Counter
L=[l.split() for l in open('/tmp/claude-0/w/lo1.txt')]
C=Counter(); ex={}
for i in range(1000,len(L),3):
    T=tok(L[i][3]); a=0
    while T[a] in ('0','10'): a+=1
    D=[k for k in range(a,len(T)) if T[k] in ('0','10')]
    for p,q in zip(D,D[1:]):
        W=T[p+1:q]; kind=(T[p],T[q])
        const = len(set(W))<=1
        C[(kind,const)]+=1
        if not const: ex.setdefault(kind,[]).append((len(T)-q,' '.join(W[:12])))
for k,v in sorted(C.items()): print(k,v)
for k,v in ex.items():
    print(k, len(v)); print('  ', v[:3]); print('  min dist from right', min(x[0] for x in v))
