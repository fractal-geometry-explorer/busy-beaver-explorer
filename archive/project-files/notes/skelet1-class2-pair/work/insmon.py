import sys,time,collections,pickle; sys.path.insert(0,'py')
import absm
from counter import *
from tparse import parse_tokens
from fastabs import fstep
log=collections.Counter(); mins={}
orig=absm.ins
def ins2(P):
    if P and isinstance(P[-1],tuple) and len(P[-1])==3 and P[-1][0]==1 and P[-1][1]==1:
        V=P[-1][2]; top=len(P)==1; log['wallP-top' if top else 'wallP-in']+=1
        if top: return orig(P)
        if V<mins.get('V',10**999): mins['V']=V; mins['ctx']=P[-3:]
    else: log['other']+=1
    return orig(P)
absm.ins=ins2
M=sys.argv[1]; N=int(sys.argv[2])
st,s0,k0=first_K(M); got=[None]
def lg(steps,sweeps,state,why,pre): got[0]=parse_tokens(build(*state)); return False
drive(st,s0,k0,lg)
it,a,b=got[0]; t0=time.time(); n=0
while n<N and time.time()-t0<float(sys.argv[3]):
    it,a,b,r,k=fstep(it,a,b); n+=1
print(M,n,log,mins)
