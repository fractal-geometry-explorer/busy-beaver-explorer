from mutlib import *
from collections import Counter
b={'111':0,'110':1}
C=Counter()
for fn in ('lo1.txt','lo5.txt'):
  for line in open(fn):
    f=line.split(); T=tok(f[3])
    if T is None: continue
    n=len(T)
    for k in range(n):
        if T[k]=='10' and 2<n-k<n-30:
            j=k+1
            while T[j] not in('0','10'): j+=1
            W=''.join('xy'[b[w]] for w in T[k+1:j])
            C[(T[k-2], T[k-1], W[:3])]+=1
for k in sorted(C): print(k,C[k])
