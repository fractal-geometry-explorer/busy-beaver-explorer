import itertools, sys, pickle
from tab import run
from collections import Counter
NV=range(0,5); MV=range(0,6); RV=range(0,4)
levels=[(n,m) for n in NV for m in MV]
S=[[a,b,c] for a in levels for b in levels for c in levels if b!=(0,0) and c!=(0,0)]
R=[list(r) for L in range(0,4) for r in itertools.product(RV,repeat=L)]
def badS(s,r): return len(s)>1 and s[0]==(0,0) and s[1][0]==2 and s[1][1] in (1,3) and r and r[0]>=1
halt_out=Counter(); into=[]; N=0
for i in range(0,len(S),60):
    cf=[(s,r) for s in S[i:i+60] for r in R]
    for c,o in zip(cf,run(cf)):
        N+=1
        if o=='HALT':
            if not badS(*c): halt_out[(tuple(c[0][:3]),)]+=1
            continue
        if isinstance(o,str): continue
        if badS(*o) and not badS(*c): into.append((c,o))
print('N',N,'halts outside badS',sum(halt_out.values()),'into badS',len(into))
print(halt_out.most_common(10)); print(into[:20])
