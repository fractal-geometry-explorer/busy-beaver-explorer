import sys, itertools
T={(0,0):(1,1,1),(0,1):(0,1,0),(1,0):(1,-1,2),(1,1):(0,1,4),(2,0):(0,-1,3),(2,1):(0,-1,1),
   (3,0):(1,-1,0),(3,1):(1,-1,5),(4,0):(1,1,0),(4,1):(0,-1,5),(5,0):(1,-1,2),(5,1):None}
def cells(runs):
    out=[]
    for i,n in enumerate(runs):
        b = out[-1] if i else 1
        for j in range(n): out.append(b^(j&1))
    return out
def runs_of(w):
    out=[];i=0
    while i<len(w) and w[i]==0: i+=1
    while i<len(w):
        j=i
        while j+1<len(w) and w[j+1]!=w[j]: j+=1
        out.append(j-i+1); i=j+1
    return out
def sim(prefix, LONG=400, K=40, M=200, G=8):
    PAD=600
    w=[0]*PAD+cells(prefix+[LONG])
    end=len(w)
    hist=[]
    for k in range(K):
        start=end-M
        h=start; q=1 if w[h]==0 else 2
        while True:
            b=w[h]; tr=T[(q,b)]
            if tr is None: return ('halt',k,hist)
            x,d,q2=tr; w[h]=x; h+=d; q=q2
            if h>start: break
            if h<3: return ('edge',k,hist)
            if q<=1 and w[h]==1 and not any(w[:h]): return ('BAD',k,hist)
        r=runs_of(w[:start-50])
        hist.append(r)
    return ('ok',K,hist)
G=8
bad=[]
for r0 in range(8,20):
  for n in (1,2,3):
    for pre in itertools.product(range(1,G),repeat=n):
        res=sim([r0]+list(pre))
        if res[0]!='ok':
            bad.append((r0,pre,res[0],res[1]))
print(len(bad))
from collections import Counter
print(Counter((b[2]) for b in bad))
for b in bad[:40]: print(b)
