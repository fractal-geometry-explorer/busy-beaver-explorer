import sys,collections; sys.path.insert(0,'py')
from counter import *
from tparse import parse_tokens
from fastabs import fstep
M=sys.argv[1]; N=int(sys.argv[2]); T=int(sys.argv[3]); start=int(sys.argv[4])
st,s0,k0=first_K(M); got=[None]
def lg(steps,sweeps,state,why,pre): got[0]=parse_tokens(build(*state)); return False
drive(st,s0,k0,lg)
it,a,b=got[0]
for n in range(N):
    if n>=T and n%int(sys.argv[5])==0:
        low=it[start:]
        dig=[x for x in low if isinstance(x,tuple) and len(x)==3]
        W=[x[2] for x in dig if (x[0]==0 and x[1]==0) or (x[0]==1 and x[1]==1)]
        Dv=[x[1] for x in dig if x[2]<=1 and not ((x[0]==0 and x[1]==0) or (x[0]==1 and x[1]==1))]
        U=[x[1] for x in dig if x[2]>1 and x[1]>1]
        Vr=[x[2] for x in dig if x[2]>1 and x[1]>1]
        L=lambda s: min(s).bit_length() if s else '-'
        print(n,'n',len(dig),'a',a.bit_length(),'minW',L(W),'minD',L(Dv),'minU',L(U),'minV',L(Vr),'nonM', sum(1 for x in low if not(isinstance(x,tuple) and len(x)==3)))
    it,a,b,r,k=fstep(it,a,b)
