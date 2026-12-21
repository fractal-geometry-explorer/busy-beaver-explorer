import itertools, sys
from tab import run
NV=range(0,6); MV=range(0,7); RV=range(0,5)
levels=[(n,m) for n in NV for m in MV]
S=[[a] for a in levels]+[[a,b] for a in levels for b in levels if b!=(0,0)]
R=[list(r) for L in (4,5) for r in itertools.product(RV,repeat=L)]
print(len(S)*len(R),file=sys.stderr)
viol=[]; halts=0; N=0
for i in range(0,len(S),40):
    cf=[(s,r) for s in S[i:i+40] for r in R if not (s[0]==(0,0) and r[0]>=1)]
    for c,o in zip(cf,run(cf)):
        N+=1
        if o=='HALT': halts+=1; viol.append(('HALT',c)); continue
        if isinstance(o,str): continue
        s,rs=o
        if s[0]==(0,0) and rs and rs[0]>=1: viol.append((c,o))
print('tested',N,'halts',halts,'viol',len(viol))
for v in viol[:30]: print(v)
