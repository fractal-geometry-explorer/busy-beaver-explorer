import sys; sys.path.insert(0,'.')
from logs import L
from law import runs
from fractions import Fraction as F
for Np,lo,hi in ((69,84,156),(141,268,620)):
    X=4**Np; prev=None
    for k,lg in enumerate(L,1):
        if k<lo or k>hi: continue
        R=[Js for n,Js in runs(lg) if n==Np]
        if not R: continue
        us=[X-J for J in R[0]]
        if prev is not None:
            P=prev; r=len(us); out=[]
            for i in range(1,r):
                w=F(4*us[i-1]-us[i],3)
                tag = 'P' if i<len(P) and w==P[i] else ('w=%s'%(w if abs(w)<10**6 else ('%.4fX'%(w/X)) ))
                out.append(tag)
            print(Np,k,'len',r,'prevlen',len(P),' '.join(out[-3:]))
        prev=us
