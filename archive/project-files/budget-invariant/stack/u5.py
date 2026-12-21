import itertools, sys
from tab import run
from collections import Counter
NV=[0,2,3,4,5]; MV=range(0,7); RV=range(0,5)
levels=[(n,m) for n in NV for m in MV]
S=[[a] for a in levels]+[[a,b] for a in levels for b in levels if b!=(0,0)]
R=[list(r) for L in range(1,6) for r in itertools.product(RV,repeat=L)]
def inv(s,r): return (not r) or (s[0][1]>=3 and s[0][0]!=1)
V=Counter(); ex={}; N=0
for i in range(0,len(S),40):
    cf=[(s,r) for s in S[i:i+40] for r in R if inv(s,r)]
    for c,o in zip(cf,run(cf)):
        N+=1
        if o=='HALT' or (isinstance(o,tuple) and not inv(*o)):
            s,r=c
            # key: zero-pattern of r
            k=(o if isinstance(o,str) else (o[0][0][0]==1, o[0][0][1]), ''.join('0' if x==0 else ('s' if x<=2 else 'L') for x in r))
            V[k]+=1; ex.setdefault(k,(c,o))
print('N',N,'viol',sum(V.values()))
for k,v in V.most_common(50): print(k,v,ex[k])
