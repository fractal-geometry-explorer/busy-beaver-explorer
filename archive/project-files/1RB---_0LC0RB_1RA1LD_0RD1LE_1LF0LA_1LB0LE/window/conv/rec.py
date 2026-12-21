from ws import *
from cost import conv, excprof
f12="DoDDoDoDDDDDoDDoDoiiDoioiiiDDoiiiiiiii"
w=Pre+list(f12)+I0
prevL=None
for e in range(12,37):
    X=list(w); pure_carry(X,0,2047)
    P,_=conv(X)
    k=len(X)
    while X[k-1]!='D': k-=1
    L=len(X)-k
    cH=sum(1 for j in range(40,k) if X[j]!='D' and P[j]=='D')
    zR=sum(1 for j in range(k,len(X)) if P[j]=='D')
    eP=excprof(P)
    w,fl=epoch(w)
    k2=len(w)
    while w[k2-1]!='D': k2-=1
    L2=len(w)-k2
    print(e,'L',L,'cH',cH,'zR',zR,'zR/L %.3f'%(zR/L),'cH/L %.3f'%(cH/L),'pred 17+2(cH+zR)',17+2*(cH+zR),'next L',L2, 'eP end',eP[len(X)])
