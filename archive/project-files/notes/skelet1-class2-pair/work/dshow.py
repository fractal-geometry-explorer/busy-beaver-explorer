import sys; sys.path.insert(0,'py')
from counter import *
from tparse import parse_tokens
from absrle import fmtI
from absm import step
M=sys.argv[1]; K0=int(sys.argv[2]); N=int(sys.argv[3]); lo,hi=int(sys.argv[4]),int(sys.argv[5])
st,s0,k0=first_K(M); cnt=[0]
def log(steps,sweeps,state,why,pre):
    cnt[0]+=1
    if cnt[0]<K0: return True
    it,a,b=parse_tokens(build(*pre))
    r=step(it,a,b)[3]
    print(cnt[0],r,len(it),fmtI(it[lo:hi],0,0)[:-10])
    return cnt[0]<K0+N
drive(st,s0,k0,log)
