import itertools, sys, pickle
from tab import run
from collections import defaultdict, Counter
NV=range(0,6); MV=range(0,7); RV=range(0,5)
levels=[(n,m) for n in NV for m in MV]
S=[[a] for a in levels]+[[a,b] for a in levels for b in levels if b!=(0,0)]
R=[list(r) for L in range(0,6) for r in itertools.product(RV,repeat=L)]
nxt={}
for i in range(0,len(S),40):
    cf=[(s,r) for s in S[i:i+40] for r in R]
    for c,o in zip(cf,run(cf)):
        key=(tuple(c[0]),tuple(c[1]))
        nxt[key]=o if isinstance(o,str) else (tuple(o[0]),tuple(o[1]))
halt=set(k for k,o in nxt.items() if o=='HALT')
pred=defaultdict(list)
for k,o in nxt.items():
    if isinstance(o,tuple): pred[o].append(k)
dang=set(halt); fr=list(halt)
while fr:
    x=fr.pop()
    for p in pred.get(x,[]):
        if p not in dang: dang.add(p); fr.append(p)
print('configs',len(nxt),'halt',len(halt),'dangerous',len(dang))
F=Counter((k[0][:2], 'r1>=1' if k[1] and k[1][0]>=1 else ('r1=0' if k[1] else 'blank')) for k in dang)
for x,v in F.most_common(40): print(x,v)
nh=[k for k in dang if k not in halt]
print('non-halting dangerous examples', nh[:20])
pickle.dump((nxt,dang),open('u3.pkl','wb'))
