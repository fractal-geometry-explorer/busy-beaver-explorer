import sys,time,collections; sys.path.insert(0,'py')
import absm
from counter import *
from tparse import parse_tokens
from fastabs import fstep
from absrle import fmtI
ev=[]; cur={}
orig=absm.ins
def ins2(P):
    if len(P)>1 and isinstance(P[-1],tuple) and len(P[-1])==3 and P[-1][0]==1 and P[-1][1]==1:
        ev.append((cur['n'],P[-1][2],fmtI(P[-4:],0,0)[:-10]))
    return orig(P)
absm.ins=ins2
M=sys.argv[1]; N=int(sys.argv[2])
st,s0,k0=first_K(M); got=[None]
def lg(steps,sweeps,state,why,pre): got[0]=parse_tokens(build(*state)); return False
drive(st,s0,k0,lg)
it,a,b=got[0]; hist=collections.deque(maxlen=6)
for n in range(N):
    cur['n']=n; ne=len(ev)
    it,a,b,r,k=fstep(it,a,b)
    hist.append(r)
    if len(ev)>ne: print(n,'V=%d'%ev[-1][1],'P..',ev[-1][2],'| rule',r,'| prev',list(hist)[:-1]); sys.stdout.flush()
