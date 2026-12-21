import sys; sys.path.insert(0,'.')
from logs import L
from law import runs
for Np,lo,hi in ((69,84,164),(141,268,740)):
    X=4**Np; prev=None; out=[]
    for k,lg in enumerate(L,1):
        if k<lo or k>hi: continue
        R=[Js for n,Js in runs(lg) if n==Np]
        if not R: continue
        us=[X-J for J in R[0]]
        if prev is not None and len(us)>len(prev) and len(prev)>=1:
            e=us[len(prev)-1]
            out.append('%d:%.4g'%(k,(16*e+30)/(X/4)))
        prev=us
    print(Np,' '.join(out))
