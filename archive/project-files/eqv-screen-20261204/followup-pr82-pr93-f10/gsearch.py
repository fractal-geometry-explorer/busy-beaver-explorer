import sys, itertools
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
ya,yb,xa,xb=map(int,sys.argv[1:5])
YH=hist(TY,yb+1); XH=hist(TX,xb+1)
words=[''.join(p) for L in (1,2,3) for p in itertools.product('01',repeat=L)]
def enc(cells,m): return ''.join(m[c] for c in cells).rstrip('0')
for ty in range(ya,yb+1):
    yt,yh,yq=YH[ty]; hi=max(yt)+1
    res=[]
    for tx in range(xa,xb+1):
        xt,xh,xq=XH[tx]; xhi=max(xt)+1
        # left part: X tape left of xh-a equals h(Y left of yh-b)
        for b in (0,1):
            Lc=[yt.get(c,0) for c in range(-30,yh-b+ (0))]
            Ls=enc(Lc,{0:'0',1:'11'})
            # find a: X string from -30+off ... need offset: use leftmost 1 alignment
            ylo=min(c for c in yt if yt[c]); xlo=min(c for c in xt if xt[c])
            Ls=enc([yt.get(c,0) for c in range(ylo,yh-b)],{0:'0',1:'11'})
            Xl=''.join(str(xt.get(c,0)) for c in range(xlo,xlo+len(Ls)))
            if Xl!=Ls: continue
            a=xh-(xlo+len(Ls))
            if not -1<=a<=4: continue
            for g0 in words:
              for g1 in words:
                if g0==g1: continue
                for bb in (0,1,2):
                  Rs=enc([yt.get(c,0) for c in range(yh+bb,hi+1)],{0:g0,1:g1})
                  for aa in range(0,6):
                    Xr=''.join(str(xt.get(c,0)) for c in range(xh+aa,xhi+1)).rstrip('0')
                    if Xr==Rs and len(Rs)>=6: res.append((tx,chr(65+xq),b,a,bb,aa,g0,g1))
    print(ty,chr(65+yq),yt.get(yh,0),res[:8],len(res))
