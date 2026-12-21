import pickle, sys, itertools
import numpy as np
from collections import defaultdict, Counter
E=[]
for f in sys.argv[1:]: E+=pickle.load(open(f,'rb'))
def chainlen(s):
    k=0
    while k<len(s) and s[k][0]==2: k+=1
    return k
def ccls(x,cap): return x if x<cap else cap
def key(s,r):
    k=chainlen(s)
    top=s[0]
    return (ccls(r[0],6), ccls(r[1],5) if len(r)>1 else 'E', (ccls(r[2],3) if len(r)>2 else 'E') if (r[0] in (2,) or (len(r)>1 and r[1]<=2)) else '-',
            ccls(top[0],6) if top[0]!=2 else 2, min(k,1) if top[0]==2 else ccls(s[1][0],3) if len(s)>1 and top[0] in (0,3,4,5) else '-' , ccls(top[1],4))
def suffix(a,b):
    k=0
    while k<min(len(a),len(b)) and a[-1-k]==b[-1-k]: k+=1
    return k
G=defaultdict(list)
for (s,r),o in E:
    s=list(s); r=list(r); s2,r2=list(o[0]),list(o[1])
    ks=suffix(s,s2); kr=suffix(r,r2)
    G[key(s,r)].append((s,r,s2,r2,len(s)-ks,len(r)-kr))
def feats(s,r):
    f=[1]
    for i in range(3):
        f+= list(s[i]) if i<len(s) else [0,0]
    for i in range(4): f.append(r[i] if i<len(r) else 0)
    return f
names=['1','n0','m0','n1','m1','n2','m2','r1','r2','r3','r4']
from fractions import Fraction
def fit(X,y):
    X=np.array(X,dtype=np.int64); y=np.array(y,dtype=np.int64)
    nf=X.shape[1]
    var=[j for j in range(1,nf) if len(set(X[:,j]))>1]
    for k in range(0,4):
        for sub in itertools.combinations(var,k):
            cols=[0]+list(sub)
            A=X[:,cols].astype(float)
            c,*_=np.linalg.lstsq(A,y.astype(float),rcond=None)
            c=np.round(c*2)/2
            if np.allclose(A@c,y):
                full=np.zeros(nf); full[cols]=c; return full
    return None
def fmt(c):
    t=[]
    for v,nm in zip(c,names):
        if abs(v)<1e-9: continue
        t.append(f"{v:+g}" if nm=='1' else (f"{'+' if v>0 else '-'}{'' if abs(v)==1 else f'{abs(v):g}*'}{nm}"))
    return ''.join(t) or '0'
nrules=0; unfit=0
for k,ex in sorted(G.items(), key=lambda x:-len(x[1])):
    # structure: consumed (ds,dr), produced lengths
    shapes=Counter((d,e,len(s2)-(len(s)-d),len(r2)-(len(r)-e)) for s,r,s2,r2,d,e in ex)
    shp,cnt=shapes.most_common(1)[0]
    d,e,ps,pr=shp
    sub=[x for x in ex if (x[4],x[5],len(x[2])-(len(x[0])-x[4]),len(x[3])-(len(x[1])-x[5]))==shp]
    X=[feats(s,r) for s,r,*_ in sub]
    outs=[]
    ok=True
    for j in range(ps):
        for t in range(2):
            c=fit(X,[x[2][j][t] for x in sub])
            if c is None: ok=False; outs.append('?')
            else: outs.append(fmt(c))
    rs=[]
    for j in range(pr):
        c=fit(X,[x[3][j] for x in sub])
        if c is None: ok=False; rs.append('?')
        else: rs.append(fmt(c))
    nrules+=1
    if not ok: unfit+=1
    lev=['('+outs[2*j]+','+outs[2*j+1]+')' for j in range(ps)]
    print(f"{len(ex):6d} {k} drop s{d} r{e} -> [{', '.join(lev)}] [{', '.join(rs)}]  {'' if len(shapes)==1 else 'shapes:'+str(len(shapes))} {'' if ok else 'UNFIT'}")
print('keys',nrules,'unfit',unfit)
