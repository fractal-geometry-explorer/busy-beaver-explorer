from ws import *
from cost import conv, excprof
from fractions import Fraction as F
import math
f12="DoDDoDoDDDDDoDDoDoiiDoioiiiDDoiiiiiiii"
w=Pre+list(f12)+I0
def l2(x): return math.log2(x) if x>0 else -999
for e in range(12,40):
    X=list(w); pure_carry(X,0,2047)
    m=0; ms=[]
    for t in X:
        ms.append(m)
        if t=='D': m=2*m+1
        else: b=1 if t=='i' else 0; m=(b+m)//2
    P,steps=conv(X)
    eX=excprof(X); eP=excprof(P)
    k=len(X)
    while X[k-1]!='D': k-=1
    G=range(40,k)
    SG=sum(F(2)**eX[j] for j in G); SGn=sum(F(2)**eP[j] for j in G)
    SF=sum(F(2)**eP[j] for j in range(k,len(X)))
    nd=sum(1 for j in G if X[j]!='D'); nc=sum(1 for j in G if X[j]!='D' and P[j]=='D')
    # D-followed digits
    afterD=sum(1 for j in G if X[j]!='D' and X[j-1]=='D'); afterDc=sum(1 for j in G if X[j]!='D' and X[j-1]=='D' and P[j]=='D')
    print(e,'len',len(X),'G',k-40,'minG',min(eX[j] for j in G),'maxG',max(eX[j] for j in G),
      'log2S(G) old %.2f new %.2f'%(l2(SG),l2(SGn)),'S(Fnew) %.3g'%float(SF),'digitsG',nd,'conv',nc,'afterD',afterD,afterDc,'|F|',len(X)-k,'mF',ms[k])
    w,fl=epoch(w)
