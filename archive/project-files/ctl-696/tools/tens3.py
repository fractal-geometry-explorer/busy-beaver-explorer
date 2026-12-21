from mutlib import *
from collections import Counter
L=[l.split() for l in open('/tmp/claude-0/w/lo1.txt')]
b={'111':0,'110':1}
def gapinfo(T):
    n=len(T); out=[]
    for k in range(n):
        if T[k]=='10' and 2<n-k<n-30:
            j=k+1
            while T[j] not in('0','10'): j+=1
            out.append((n-k,[b[w] for w in T[k+1:j]], b.get(T[k-1],T[k-1])))
    return out
prev=None; C=Counter(); ex=[]
for i in range(200,len(L)):
    g=gapinfo(tok(L[i][3]))
    if prev is not None and g!=prev and len(g)==1 and len(prev)==1:
        (d0,W,l0),(d1,V,l1)=prev[0],g[0]
        pred=[]; c=1
        for w in W: pred.append(c^w); c=w
        m=V[:len(W)]==pred
        C[(m,len(V)-len(W))]+=1
        if not m and len(ex)<6: ex.append((i,W,V,pred))
    if g!=prev: prev=g
print(C)
for e in ex: print(e)
