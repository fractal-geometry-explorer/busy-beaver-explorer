import sys,os,time,hashlib
A='/home/user/busy-beaver-explorer/holdouts/1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---/py/abs'
sys.path.insert(0,'.'); sys.path.insert(0,A); sys.path.insert(0,A+'/..')
from linh import P, STATS
import absm
from counter import first_K, drive, build
from tparse import parse_tokens
from fastabs import fstep
K=5000; TB=30; TH=2**TB; Hs=P({1:1})
fatal=[]; oi=absm.ins
def ins_watch(Q):
    if len(Q)>1 and isinstance(Q[-1],tuple) and len(Q[-1])==3 and Q[-1][0]==1 and Q[-1][1]==1 and Q[-1][2]<=1: fatal.append(1)
    return oi(Q)
absm.ins=ins_watch
def big(x): return isinstance(x,P) or x>=TH
def trim(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and big(x[1]) and big(x[2]): return it[:i]+[(1,Hs,Hs)]
    return it
st,s0,k0=first_K('A'); cnt=[0]; got=[None]
def lg(steps,sweeps,state,why,pre):
    cnt[0]+=1
    if cnt[0]>=K: got[0]=parse_tokens(build(*state)); return False
    return True
drive(st,s0,k0,lg); it,a,b=got[0]
# the start has real values >= TH below the cut; make them symbolic too: replace by the stand-in
it=trim(it); a=Hs+a%2; b=Hs+b%2
OFF=[0,0,0]; n=0; t0=time.time(); N=int(sys.argv[1]) if len(sys.argv)>1 else 10**9
while n<N:
    it,a,b,r,_=fstep(it,a,b); it=trim(it)
    if not isinstance(a,P) or a<Hs: a=Hs+a%2
    if not isinstance(b,P) or b<Hs: b=Hs+b%2
    n+=1
    if fatal: print('FATAL step',n); print(it[:20]); break
    if n%50==0:
        for x in it:
            if isinstance(x,tuple) and len(x)==3:
                for y in x[1:]:
                    if isinstance(y,P): OFF[0]=max(OFF[0],abs(y.c.get(0,0))); OFF[1]=min(OFF[1],y.c.get(0,0))
        for y in (a,b):
            if isinstance(y,P): OFF[2]=max(OFF[2],abs(y.c.get(0,0)))
    if n%200000==0: print(n,'%.0fs'%(time.time()-t0),STATS,'maxoff items 2^%d minoff %d maxoff ab 2^%d'%(OFF[0].bit_length(),OFF[1],OFF[2].bit_length()),flush=True)
print('done',n,STATS,'maxoff items',OFF[0],'minoff',OFF[1],'maxoff ab',OFF[2])
