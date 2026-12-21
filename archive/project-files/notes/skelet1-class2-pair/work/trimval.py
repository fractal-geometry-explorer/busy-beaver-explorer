import sys,collections; sys.path.insert(0,'py')
from counter import *
from tparse import parse_tokens
from fastabs import fstep
from absm import step
from absrle import fmtI
M=sys.argv[1]; K=int(sys.argv[2]); N=int(sys.argv[3]); TB=int(sys.argv[4]); ntop=int(sys.argv[5])
TH=2**TB; H=2**(TB+60)
def big(n): return n>=TH
def isbound(x):
    if x=='M' or (isinstance(x,tuple) and x[0]=='Y'): return True
    k,u,v=x
    return (k==0 and u==0) or (k==1 and u==1) or v<=1
HB=2**(TB+300)
from trim2 import capmid
def trim(it):
    return capmid(it)
    for i,x in enumerate(it):
        if i<ntop: continue
        if isinstance(x,tuple) and len(x)==3 and big(x[1]) and big(x[2]): return it[:i]+[(0,HB,HB)]
    return it
st,s0,k0=first_K(M); cnt=[0]; got=[None]
def lg(steps,sweeps,state,why,pre):
    cnt[0]+=1
    if cnt[0]>=K: got[0]=parse_tokens(build(*state)); return False
    return True
drive(st,s0,k0,lg)
it0,a0,b0=got[0]
def tops(seq_it): return fmtI(seq_it[:ntop],0,0)[:-10]
# real
real=[]; it,a,b=it0,a0,b0
for n in range(N):
    t=tops(it)
    if not real or real[-1]!=t: real.append(t)
    it,a,b,r,k=fstep(it,a,b)
# trimmed
tr=[]; it,a,b=trim(it0),a0,b0
for n in range(N):
    t=tops(it)
    if not tr or tr[-1]!=t: tr.append(t)
    try: it,a,b,r,k=fstep(it,a,b)
    except Exception as e: print('trim NI',e); break
    it2=trim(it)
    if it2 is not it: a+=HB; b+=2*HB
    it=it2
    if len(tr)>len(real)+5: break
m=0
while m<min(len(real),len(tr)) and real[m]==tr[m]: m+=1
print('real top-changes',len(real),'trim top-changes',len(tr),'agree prefix',m)
for i in range(max(0,m-2),min(m+3,len(real))): print(' R',real[i][:150])
for i in range(max(0,m-2),min(m+3,len(tr))): print(' T',tr[i][:150])
