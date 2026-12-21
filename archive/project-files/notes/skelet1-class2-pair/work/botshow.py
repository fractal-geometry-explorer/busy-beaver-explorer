import sys,time; sys.path.insert(0,'py')
from counter import *
from tparse import parse_tokens
from inv10 import *
def split(it):
    lv=[]; cur=None
    for x in it:
        if isinstance(x,tuple) and len(x)==3:
            if cur is None or (x[0]==0 and x[1]==0) or (x[0]==1 and x[1]==1): cur=[x]; lv.append(cur)
            else: cur.append(x)
        else: cur=None
    return lv
M=sys.argv[1]; K0=int(sys.argv[2]); N=int(sys.argv[3])
st,s0,k0=first_K(M); cnt=[0]
def log(steps,sweeps,state,why,pre):
    cnt[0]+=1
    if cnt[0]<K0: return True
    it,a,b=parse_tokens(build(*state))
    if not (isinstance(it[-1],tuple) and len(it[-1])==3): print(cnt[0],'M bottom'); return cnt[0]<K0+N
    ds=split(it)[-1][::-1]; n=len(ds); R=Rof(ds)
    s=[]
    for i,d in enumerate(ds):
        t=ds[i+1:]; r=Rof(t); p=len(t)
        fuel=d[2]-Rd(d,r)-1
        s.append('%s%d%s%s'%('o' if d[0]==0 else 'i', (d[1]+r+(1 if d[0]==0 else 0))%2, '+' if fuel>=0 else '-', 'P' if (d[2]+d[0])%2 else '.'))
    print(cnt[0],'n',n,'a%2',a%2,'b%2',b%2,'R%2',R%2,' '.join(s[::-1])[:400])
    return cnt[0]<K0+N
drive(st,s0,k0,log)
