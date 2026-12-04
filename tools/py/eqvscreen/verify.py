import sys, json, math
from match import parse, seqs
D=parse(sys.argv[1])
def d2(x): return [x[i+2]-2*x[i+1]+x[i] for i in range(len(x)-2)]
S={m:{k:d2(v) for k,v in seqs(ev).items()} for m,ev in D.items()}
def tailfit(a,b,shift):
    # align a[t] with b[t+shift]; find longest suffix of overlap where a*p == b*q for fixed (p,q)
    pairs=[(a[t],b[t+shift]) for t in range(len(a)) if 0<=t+shift<len(b)]
    if len(pairs)<20: return 0,len(pairs),None
    # ratio from last nonzero pair
    p=q=None; n=0; nz=0
    for x,y in reversed(pairs):
        if p is None:
            if x==0 and y==0: n+=1; continue
            if x==0 or y==0: break
            g=math.gcd(x,y); p,q=y//g,x//g  # a*p == b*q
        if x*p!=y*q: break
        n+=1
        if x: nz+=1
    return n,len(pairs),(q,p),
def best(a,b):
    res=None
    for sa,sb in (('R','R'),('L','L'),('R','L'),('L','R')):
        A,B=S[a][sa],S[b][sb]
        for sh in range(-60,61):
            r=tailfit(A,B,sh)
            n,tot=r[0],r[1]
            if tot>=20 and (res is None or n/tot>res[0] or (n/tot==res[0] and n>res[1])): res=(n/tot,n,tot,sa,sb,sh,r[2] if len(r)>2 else None)
    return res
def score(a,b):
    # need both sides to match under one side mapping
    out={}
    for mp in ((('R','R'),('L','L')),(('R','L'),('L','R'))):
        tot=[]
        for sa,sb in mp:
            A,B=S[a][sa],S[b][sb]; bestn=None
            for sh in range(-60,61):
                r=tailfit(A,B,sh)
                if r[1]>=20:
                    f=r[0]/r[1]
                    if bestn is None or f>bestn[0]: bestn=(round(f,3),r[0],r[1],sh,r[2] if len(r)>2 else None)
            tot.append(bestn)
        out['same' if mp[0][1]=='R' else 'mirror']=tot
    return out
if __name__=='__main__':
    pairs=json.load(open(sys.argv[2]))
    res=[]
    for n,a,b in pairs[:int(sys.argv[3])]:
        res.append((n,a,b,score(a,b)))
    json.dump(res,open('verified.json','w'),indent=0)
