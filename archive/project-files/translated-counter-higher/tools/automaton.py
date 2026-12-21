import random,sys,collections
from auto import events,tk,Inv
from rpcheck_lib import asctr,totoks,strip
from incf import rpf
def trimr(r):
    r=list(r)
    while r and r[-1]==0: r.pop()
    return tuple(r)
def transitions(ws,d0,M):
    ev,_=events(tk(ws,d0)); rs=[e for e in ev if e[0] in 'ER']; out=[]
    for a,b in zip(rs,rs[1:]):
        s=strip(a[2])
        if not s: return None
        kk,(top,ds)=s
        r=rpf(1000,top,[],ds)
        if r is None: return None
        tx,tp,rout=r
        model=totoks(tp,list(reversed(rout)))
        nb=b[2]
        cut=len(model)-2*M
        if cut<1 or model[:cut]!=nb[:cut]: return ('mismatch',)
        key=(tuple(model[cut:]),tuple(a[2][len(a[2])-kk:]),trimr(a[3]),tp)
        val=(b[0],tuple(nb[cut:]),trimr(b[3]) if b[0]=='E' else ())
        out.append((key,val))
    return out
if __name__=='__main__':
    random.seed(int(sys.argv[1])); N=int(sys.argv[2]); M=int(sys.argv[3])
    T=collections.defaultdict(collections.Counter); bad=collections.Counter(); n=0
    while n<N:
        k=random.randint(2,12); ws=''.join(random.choice('m0123') for _ in range(k)); d0=random.choice('0123')
        if not Inv(ws,d0): continue
        n+=1
        tr=transitions(ws,d0,M)
        if tr is None or tr==('mismatch',): bad[str(tr)]+=1; continue
        for kk,v in tr: T[kk][v]+=1
    conf=sum(1 for kk in T if len(T[kk])>1)
    print('keys',len(T),'conflicts',conf,'bad',dict(bad))
    for kk in list(T)[:0]: print(kk,T[kk])
