import sys
from tmplib import *
TX,TY=parse(X),parse(Y)
def hist(T,n):
    tape={};h=0;q=0;H=[]
    for t in range(n):
        H.append((dict(tape),h,q))
        s=tape.get(h,0);r=T[(q,s)]
        if r is None: break
        tape[h]=r[0];h+=r[1];q=r[2]
    return H
ya,yb,xa,xb,W=map(int,sys.argv[1:6])
YH=hist(TY,yb+1); XH=hist(TX,xb+1)
ANC=-500
def img(yt):
    m={};p=0
    for c in range(ANC,300):
        if yt.get(c,0): m[p]=1;m[p+1]=1;p+=2
        else: m[p]=0;p+=1
    return m
def pos(yt,y):
    return sum(2 if yt.get(c,0) else 1 for c in range(ANC,y))
# offset from sync at ya/xa: X pos = imgpos + OFF
yt,yh,yq=YH[ya]; xt,xh,xq=XH[xa]
OFF=xh-pos(yt,yh)
for ty in range(ya,yb+1):
    yt,yh,yq=YH[ty]; m=img(yt); hy=pos(yt,yh)+OFF
    c=[]
    for tx in range(xa,xb+1):
        xt,xh,xq=XH[tx]
        if abs(xh-hy)>W: continue
        keys=set(k-OFF for k in xt if xt[k])|set(k for k in m if m[k])
        d=sorted(k+OFF-hy for k in keys if xt.get(k+OFF,0)!=m.get(k,0))
        if all(abs(k)<=W for k in d): c.append((tx,chr(65+xq),xh-hy,tuple(d)))
    print(ty,chr(65+yq),yt.get(yh,0),c[:6])
