from ws import *
from cost import conv, excprof
f12="DoDDoDoDDDDDoDDoDoiiDoioiiiDDoiiiiiiii"
w=Pre+list(f12)+I0
for e in range(12,30):
    X=list(w); c=pure_carry(X,0,2047)
    P,steps=conv(X)
    eX=excprof(X); eP=excprof(P)
    k=len(X)
    while X[k-1]!='D': k-=1
    ks=len(X)-17
    print(e,'F start',k,'eX',eX[k],'eP',eP[k],' I start eX',eX[ks],'eP',eP[ks],' max eP after Pre',max(eP[41:len(X)]),' eP end',eP[len(X)], 'conversions in G', sum(1 for j in range(40,k) if X[j]!='D' and P[j]=='D'))
    w,fl=epoch(w)
