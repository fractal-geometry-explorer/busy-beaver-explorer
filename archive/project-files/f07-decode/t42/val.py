import sys; sys.setrecursionlimit(10000)
from bacc2 import *
def cells(S):
    out=[]
    for w,n in reversed(S.r):
        out.extend(list(w)*n)
    return out
def direct(t):
    tape={}; p=0; s=0
    for _ in range(t):
        r=tape.get(p,0); w,d,ns=T[(s,r)]; tape[p]=w; p+=d; s=ns
    return tape,p,s
import time
for target in [10**4, 10**5, 10**6, 3*10**6]:
    t0=time.time(); res=run(target); 
    st,t,L,R,s=res[:5]
    tape,p,s2=direct(t)
    l=cells(L); r=cells(R)
    ok = s==s2
    for i,b in enumerate(l):
        if tape.get(p-1-i,0)!=b: ok=False; break
    for i,b in enumerate(r):
        if tape.get(p+i,0)!=b: ok=False; break
    # also tape cells beyond lists must be 0
    nz=[k for k,v in tape.items() if v and not (p-len(l)<=k<p+len(r))]
    print(target, t, 'macros',res[5] if len(res)>5 else '', 'state',s,s2,'match',ok and not nz, 'runs',len(L.r),len(R.r), round(time.time()-t0,1),'s')
