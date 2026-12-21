from mutlib import *
from collections import Counter
L=[l.split() for l in open('/tmp/claude-0/w/lo1.txt')]
C=Counter()
for i in range(1000,len(L)):
    T=tok(L[i][3]); a=0
    while T[a] in ('0','10'): a+=1
    D=[k for k in range(a,len(T)) if T[k] in ('0','10')]
    for p,q in zip(D,D[1:]):
        W=T[p+1:q]
        if len(W)<=8: C[(T[p],''.join('x' if w=='111' else 'y' for w in W),T[q])]+=1
for k,v in sorted(C.items(),key=lambda kv:(kv[0][0],kv[0][2],len(kv[0][1]),kv[0][1])): print(k,v)
