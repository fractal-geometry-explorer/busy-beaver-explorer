from mutlib import *
from collections import Counter
import sys
b={'111':0,'110':1}
C=Counter(); best=[]
for fn in ('lo1.txt','lo5.txt'):
  for line in open(fn):
    f=line.split(); T=tok(f[3])
    if T is None: continue
    n=len(T)
    for k in range(n):
        if T[k]=='10' and 2<n-k<n-30:
            j=k+1
            while T[j] not in('0','10'): j+=1
            W=[b[w] for w in T[k+1:j]]; nx=W.count(0)
            C[(nx, T[k-1])]+=1
            if nx<=1: best.append((fn,f[0],n-k,T[k-1],W))
for k in sorted(C)[:12]: print(k,C[k])
print(len(best)); print(best[:10])
