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
ya,yb,xa,xb,step=map(int,sys.argv[1:6])
YH=hist(TY,yb+1); XH=hist(TX,xb+1)
def yimg(yt,yh,yq):
    s=''
    for c in range(-20,40):
        v=yt.get(c,0); b='11' if v else '0'
        if c==yh: b='['+chr(97+yq)+']'+b
        s+=b
    return s
for t in range(ya,yb+1): print('Y',t,yimg(*YH[t]))
for t in range(xa,xb+1,step):
    xt,xh,xq=XH[t]
    print('X',t,''.join(('['+chr(65+xq)+']' if c==xh else '')+str(xt.get(c,0)) for c in range(-25,40)))
