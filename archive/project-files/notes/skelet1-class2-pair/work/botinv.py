import sys,time,collections; sys.path.insert(0,'py')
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
def diag(ds,a,b):
    R=Rof(ds); n=len(ds); P2=2**(n+1)
    base=dict(b_odd=b%2==1,par=(a+R)%2==0,aR=a+R+2>=P2,bR=b+3+2*R>=P2,lsb=ds[0][2]>=R+1)
    def allc(P):
        f=[]
        for i,d in enumerate(ds):
            t=ds[i+1:]
            if not P(d,Rof(t),len(t)): f.append(len(t))
        return f
    fa=allc(PA); f0=allc(lambda d,r,p:PB(0,d,r,p)); f1=allc(lambda d,r,p:PB(1,d,r,p))
    return base,fa,f0,f1
if __name__!="__main__": raise ImportError("lib")
M=sys.argv[1]; secs=float(sys.argv[2])
st,s0,k0=first_K(M); cnt=[0]; c=collections.Counter(); t0=time.time()
def log(steps,sweeps,state,why,pre):
    cnt[0]+=1
    p=parse_tokens(build(*state))
    if p is None: c['noparse']+=1; return True
    it,a,b=p
    if not (isinstance(it[-1],tuple) and len(it[-1])==3): c['M-bottom']+=1; return time.time()-t0<secs
    lv=split(it); ds=lv[-1][::-1]
    base,fa,f0,f1=diag(ds,a,b)
    for k,v in base.items():
        if not v: c['base-'+k]+=1
    # failures excluding p=0 (top digit)
    ok=[not [p for p in f if p>0] for f in (fa,f0,f1)]
    c['alt'+''.join('Y' if o else 'n' for o in ok)]+=1
    return time.time()-t0<secs
drive(st,s0,k0,log); print(cnt[0],c)
