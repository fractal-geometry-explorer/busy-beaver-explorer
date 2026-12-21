import sys
from collections import Counter,defaultdict
from tmplib import *
TX,TY=parse(X),parse(Y)
Y0,X0,NY,W=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
ANC=-3000
def runto(T,n):
    tape={};h=0;q=0
    for t in range(n):
        s=tape.get(h,0);r=T[(q,s)]; tape[h]=r[0];h+=r[1];q=r[2]
    return tape,h,q
yt,yh,yq=runto(TY,Y0); xt,xh,xq=runto(TX,X0)
def ximgpos(p):  # X position of Y cell p, given anchor
    return XA+sum(2 if yt.get(c,0) else 1 for c in range(ANC,p))
# determine XA by aligning: image of Y nonzero region vs X nonzero region leftmost 1
ylo=min(c for c in yt if yt[c]); xlo=min(c for c in xt if xt[c])
XA=0; XA=xlo-ximgpos(ylo)
stats=defaultdict(Counter); seq=[]
ty=0;tx=0;miss=0
while ty<NY:
    # check relation
    lo=min(list(yt)+[yh])-2; hi=max(list(yt)+[yh])+2
    hy=ximgpos(yh); 
    img={}
    p=ximgpos(lo)
    for c in range(lo,hi+1):
        if yt.get(c,0): img[p]=1;img[p+1]=1;p+=2
        else: img[p]=0;p+=1
    keys=set(img)|set(k for k in xt if xt[k])
    d=[k for k in keys if xt.get(k,0)!=img.get(k,0)]
    if all(abs(k-hy)<=W for k in d) and abs(xh-hy)<=W:
        s=yt.get(yh,0)
        key=(chr(65+yq),s)
        tpl=(chr(65+xq),xh-hy,''.join(str(xt.get(hy+k,0)) for k in range(-W,W+2)),''.join(str(img.get(hy+k,0)) for k in range(-W,W+2)))
        stats[key][tpl]+=1; seq.append((ty,tx,key,tpl))
        r=TY[(yq,s)]
        if r is None: print("Y halt");break
        yt[yh]=r[0];yh+=r[1];yq=r[2];ty+=1; continue
    s=xt.get(xh,0); r=TX[(xq,s)]
    if r is None: print("X halt"); break
    xt[xh]=r[0];xh+=r[1];xq=r[2];tx+=1
    if tx>NY*30: print("stuck at",ty,yq); break
print("Y steps",ty,"X steps",tx)
for k in sorted(stats):
    print(k, len(stats[k]))
    for v,c in stats[k].most_common(8): print("   ",v,c)
