from mutlib import *
from collections import Counter
b={'111':0,'110':1}
def info(T):
    n=len(T)
    D=[k for k in range(n) if T[k]=='10' and 2<n-k<n-30]
    if len(D)!=1: return None
    k=D[0]; a=k-1
    while T[a] in b: a-=1
    j=k+1
    while T[j] in b: j+=1
    return n-k,[b[w] for w in T[a+1:k]],[b[w] for w in T[k+1:j]]
C=Counter()
for fn in ('lo1.txt',):
  prev=None
  for line in open(fn):
    T=tok(line.split()[3])
    if T is None: continue
    g=info(T)
    if g and prev and g!=prev:
        (d0,A0,W0),(d1,A1,W1)=prev,g
        # left: v[i]=w[i]^w[i+1], last uses 0 (10 as x); compare suffix aligned at the 10
        pl=[A0[i]^(A0[i+1] if i+1<len(A0) else 0) for i in range(len(A0))]
        m=min(len(pl),len(A1))
        okL=pl[len(pl)-m:]==A1[len(A1)-m:]
        pg=[]; c=1
        for w in W0: pg.append(c^w); c=w
        okR=W1[:len(W0)]==pg
        C[(d1-d0,okL,okR)]+=1
    if g: prev=g
for k in sorted(C): print(k,C[k])
print('---')
prev=None; c=0
for line in open('lo1.txt'):
    T=tok(line.split()[3])
    if T is None: continue
    g=info(T)
    if g and prev and g!=prev and g[0]-prev[0]==1 and c<4:
        print(''.join('xy'[v] for v in prev[1]),'|',''.join('xy'[v] for v in prev[2]))
        print(''.join('xy'[v] for v in g[1]),'|',''.join('xy'[v] for v in g[2])); print(); c+=1
    if g: prev=g
