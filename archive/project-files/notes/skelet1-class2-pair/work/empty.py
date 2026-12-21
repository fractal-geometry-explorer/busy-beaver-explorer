import sys,time,collections; sys.path.insert(0,'py')
from counter import *
from tparse import parse_tokens
from fastabs import fstep
def isW(x): return isinstance(x,tuple) and len(x)==3 and ((x[0]==1 and x[1]==1) or (x[0]==0 and x[1]==0))
def isB(x): return x=='M' or (isinstance(x,tuple) and x[0]=='Y') or isW(x) or x=='I'
M=sys.argv[1]; N=int(sys.argv[2])
st,s0,k0=first_K(M); got=[None]
def lg(steps,sweeps,state,why,pre): got[0]=parse_tokens(build(*state)); return False
drive(st,s0,k0,lg)
it,a,b=got[0]; c=collections.Counter(); last={}
for n in range(N):
    for i in range(1,len(it)):
        if isW(it[i]) and isB(it[i-1]):
            key=('W-under-'+(it[i-1] if isinstance(it[i-1],str) else ('Y' if it[i-1][0]=='Y' else 'W')),min(i,9))
            c[key]+=1; last[key]=n
    it,a,b,r,k=fstep(it,a,b)
for k in sorted(c): print(k,c[k],'last at',last[k])
