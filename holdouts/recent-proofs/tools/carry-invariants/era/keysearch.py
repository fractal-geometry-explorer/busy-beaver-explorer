import json,sys,itertools,collections
from feat import parse_show
R=[json.loads(l) for f in sys.argv[1:] for l in open(f)]
R=[d for d in R if d['ev']=='A']
def F(d):
    n,nw,ws=parse_show(d['chain'])
    ws=ws+[(0,0)]*4; ph=d['ph']+[0]*5; wv=d['wave']+['-']*5
    return dict(a=d['a'],b=d['b'],Zw=ws[0][1],Zv=ws[0][0],W1=ws[1],U1=ws[2],W2=ws[3],U2=ws[4],
                ph0=ph[0],ph1=ph[1],ph2=ph[2],ph3=ph[3],wv0=wv[0],wv1=wv[1],wv2=wv[2],wv3=wv[3],
                W1e=ws[1][1]==0,U1e=ws[2][1]==0,W1k=ws[1][1],U1k=ws[2][1])
X=[(F(d),d['halt']) for d in R]
names=list(X[0][0])
def conflicts(keys):
    C=collections.defaultdict(lambda:[0,0])
    for f,h in X: C[tuple(f[k] for k in keys)][h]+=1
    bad=sum(min(v) for v in C.values()); return bad,len(C)
best=[]
for r in (1,2,3):
    for ks in itertools.combinations(names,r):
        b,n=conflicts(ks)
        best.append((b,n,ks))
    best.sort(); print(r,best[:5]); 
