import sys,os,time,hashlib
A='/home/user/busy-beaver-explorer/holdouts/1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---/py/abs'
sys.path.insert(0,'.'); sys.path.insert(0,A); sys.path.insert(0,A+'/..')
from linh2 import P, STATS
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
REP=[0]; ID={'realcut':0,'realcut_ex':None,'newkept':0}; n_=[0]; RES={}
def sym2(x): return isinstance(x,tuple) and len(x)==3 and isinstance(x[1],P) and isinstance(x[2],P)
def trim(it):
    for i,x in enumerate(it):
        pass
    return trim0(it)
def trim0(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and big(x[1]) and big(x[2]):
            if sym2(x):
                y=it[i+1] if i+1<len(it) else None
                if y is not None and sym2(y) and len(it)>i+2:
                    if len(it)==i+3 and it[i+2]==(1,Hs,Hs): return it
                    REP[0]+=1; return it[:i+2]+[(1,Hs,Hs)]
                if len(it)==i+2 and it[i+1]==(1,Hs,Hs): return it+[(1,Hs,Hs)]   # split a second kept level off the stand-in
                REP[0]+=1; return it[:i+1]+[(1,Hs,Hs),(1,Hs,Hs)]
            ID['realcut']+=1; ID['realcut_ex']=ID['realcut_ex'] or (n_[0],it[i-1:i+2]); return it[:i]+[(1,Hs,Hs),(1,Hs,Hs)]
    return it
st,s0,k0=first_K('A'); cnt=[0]; got=[None]
def lg(steps,sweeps,state,why,pre):
    cnt[0]+=1
    if cnt[0]>=K: got[0]=parse_tokens(build(*state)); return False
    return True
drive(st,s0,k0,lg); it,a,b=got[0]
# the start has real values >= TH below the cut; make them symbolic too: replace by the stand-in
it=trim(it); a=Hs+a%2; b=Hs+b%2
MM={}; LAST={}
def off(y): return (y-Hs) if isinstance(y,P) and isinstance(y-Hs,int) else None
n=0; t0=time.time(); N=int(sys.argv[1]) if len(sys.argv)>1 else 10**9
while n<N:
    it,a,b,r,_=fstep(it,a,b); it=trim(it)
    if not isinstance(a,P) or (a-Hs if isinstance(a-Hs,int) else 1)<0: a=Hs+a%2
    if not isinstance(b,P) or (b-Hs if isinstance(b-Hs,int) else 1)<0: b=Hs+b%2
    n+=1; n_[0]=n
    if r.startswith('wall') and len(it)>=3 and sym2(it[-3]) and sym2(it[-2]):
        o=(off(it[-3][1]),off(it[-3][2]),off(it[-2][1]),off(it[-2][2]))
        y=it[-4] if len(it)>=4 else None
        vis=off(y[2]) if isinstance(y,tuple) and len(y)==3 and isinstance(y[2],P) else 'none'
        key=(r, 'c has exact slot', 0 in o[:2], 'visitor at c-1', vis)
        RES[key]=RES.get(key,0)+1
        if not(0 in o[:2] and vis==0) and ('ex',r) not in RES: RES[('ex',r)]=(n,o)
    if len(it)>=3 and sym2(it[-3]) and sym2(it[-2]):
        for j in (1,2,3,4):
            o=off(it[-3][j]) if j<3 else off(it[-2][j-2])
            if o is not None: lo,hi=MM.get(j,(o,o)); MM[j]=(min(lo,o),max(hi,o)); LAST[j]=o
        os_=[off(it[-2][1]),off(it[-2][2])]  # second kept item (c+1)
        if None not in os_:
            hi_,lo_=max(os_),min(os_); a1,b1=MM.get('hi',(hi_,hi_)); MM['hi']=(min(a1,hi_),max(b1,hi_)); a2,b2=MM.get('lo',(lo_,lo_)); MM['lo']=(min(a2,lo_),max(b2,lo_))
    if fatal: print('FATAL step',n); print(it[:20]); break
    if n%200000==0: print(n,'%.0fs'%(time.time()-t0),'rep',REP[0],'offsets',MM,'last',LAST,'ID',ID['realcut'],'RES',{k:v for k,v in RES.items() if k[0]!='ex'},flush=True)
print('IDENTITY',ID,'RESTORE',RES); print('done',n,STATS,'rep',REP[0],'offsets',MM,'last',LAST)
