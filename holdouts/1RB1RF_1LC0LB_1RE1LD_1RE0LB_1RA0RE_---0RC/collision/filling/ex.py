import sys
from lead import powlead,T3,Z
from s import T,pk,b12,wd,words
from functools import lru_cache
RW=(1,0,0,1)
@lru_cache(None)
def send(s,f,lim=200000):
    """front f (tuple), then row. returns (front', pulled, gained)"""
    t=list(f);p=0;c=d=0;k=0
    while p>=0:
        if p==len(t):
            if s=='F': s='C';p-=1;d+=1;k+=1;continue
            t+=RW;c+=1
        a=T[(s,t[p])]
        if a[0]=='-': return None
        t[p]=int(a[0]);p+=1 if a[1]=='R' else -1;s=a[2];k+=1
        if k>lim: return None
    assert s in 'BD',s
    while len(t)>=4 and tuple(t[-4:])==RW: del t[-4:];d+=1
    z=0
    return tuple(t),c,d
def strip(f):
    while f[:4]==(0,1,1,0): f=f[4:]
    return f
def dig(u,r):
    o=()
    for _ in range(r): o+=tuple(wd[u%3]);u//=3
    return o
D=60;R=12
def lead(w):
    lo,hi,e=powlead(w);sh=Z-e-D
    a=lo*32//81//3**sh-1; b=(hi*32//81+1)//3**sh+1
    return a+1
def cleaned(H):
    s=set()
    for c in range(-1,8):
        u=H+c
        for _ in range(D-R):u=T3(u)
        s.add(u)
    return s
def cyc(f,cap=3000):
    seen={};o=[]
    while f not in seen:
        if len(o)>cap: return None
        seen[f]=len(o);o.append(f)
        r=send('E',f)
        if r is None: return 'HALT'
        f=strip(r[0])
    return o,seen[f]
W=64543873001
if __name__=="__main__":
    S={b12(pk[i]) and tuple(b12(pk[i])) for i in range(9)}
    M=int(sys.argv[1])
    top=lead(W-1);car=0
    for ep in range(M):
        w=W+ep
        t=lead(w-1);C=t//3**D;H=t%3**D
        G=set();bad=0
        for f in S:
            for _ in range(C):
                r=send('A',f)
                if r is None: bad+=1;f=None;break
                f=r[0]
            if f: G.add(f)
        us=cleaned(H); assert len(us)==1,us
        u=us.pop()
        N=set();tr=0;fail=[]
        for g in G:
            x=cyc(dig(u,R)+g)
            if x is None or x=='HALT': fail.append((words(list(g)),x));continue
            o,st=x;tr=max(tr,st);N|=set(o[st:])
        print("flip",w,"C",C,"u",u,"in",len(S),"mid",len(G),"badA",bad,"transient",tr,"cycle set",len(N),"maxlen",max(map(len,N),default=0),"fail",len(fail),fail[:3],flush=True)
        S=N
        if fail or bad: break
    if len(S)<60:
        for f in sorted(S): print(words(list(f)))
