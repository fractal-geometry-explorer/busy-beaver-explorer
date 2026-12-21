import sys,collections; sys.path.insert(0,'py')
from counter import *
from tparse import parse_tokens
from fastabs import fstep
M=sys.argv[1]; N=int(sys.argv[2]); T=int(sys.argv[3])
st,s0,k0=first_K(M); got=[None]
def lg(steps,sweeps,state,why,pre): got[0]=parse_tokens(build(*state)); return False
drive(st,s0,k0,lg)
it,a,b=got[0]; mn={}
for n in range(N):
    if n>=T:
        for i,x in enumerate(it):
            if isinstance(x,tuple) and len(x)==3:
                k,u,v=x
                cls='W' if (k==0 and u==0) or (k==1 and u==1) else ('Dv' if v<=1 else 'reg')
                val=v if cls=='W' else (u if cls=='Dv' else min(u,v))
                key=(cls,min(i,8))
                if key not in mn or val<mn[key][0]: mn[key]=(val,n,x)
    it,a,b,r,k=fstep(it,a,b)
for k in sorted(mn): print(k,mn[k])
