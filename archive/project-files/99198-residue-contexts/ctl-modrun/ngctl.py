import sys
from collections import deque
from modctl import parse, M, concrete
from hyb import search, path
C=6
def cls_next(q):  # q open class, add one 1
    return q+1 if q<=C else C+1+((q-C)%3)
class NSide:
    """far part DFA: state = (hist tuple of last n-1 closed classes (inward order, 0=B start), open) where open is
       None (just after a 0 / at start) or a run class; closing a run checks the n-gram is allowed."""
    def __init__(self,K,n,grams,ends):
        self.K=K; self.n=n; self.grams=grams; self.ends=ends
        init=((0,),None,0)   # (hist, open, zeros since close)
        self.init=init
        delta={}; todo=[init]; seen={init}
        while todo:
            a=todo.pop()
            for x in (0,1):
                b=self.step(a,x)
                if b is None: continue
                delta[(a,x)]=b
                if b not in seen: seen.add(b); todo.append(b)
        self.delta=delta; self.pred={}
        for (a,x),b in delta.items(): self.pred.setdefault(b,[]).append((x,a))
        print('far states',len(seen),file=sys.stderr)
    def step(self,a,x):
        hist,op,z=a
        if op is None:
            if x==0:
                if hist==(0,) : return a          # blank region
                if z>=1: return None              # no double zero inside
                return (hist,None,z+1)
            return (hist,1,0)
        if x==1: return (hist,cls_next(op),0)
        h2=(hist+(op,))
        if len(h2)>=self.n:
            if h2[-self.n:] not in self.grams: return None
        h2=h2[-(self.n-1):]
        return (h2,None,1)
    def push(self,st,w):
        win,q=st; ev=win[-1]
        q2=self.delta.get((q,ev))
        if q2 is None: return None
        return ((w,)+win[:-1],q2)
    def pops(self,st):
        win,q=st
        out=[(win[0],(win[1:]+(y,),q2)) for y,q2 in self.pred.get(q,[])]
        if q==self.init: out.append((win[0],(win[1:]+(0,),q)))
        return out
    def abs(self,cells):
        K=self.K; cells=list(cells)+[0]*K
        win=tuple(cells[:K]); rest=cells[K:]
        while rest and rest[-1]==0: rest.pop()
        q=self.init
        for x in reversed(rest):
            q=self.delta.get((q,x))
            if q is None: return None
        return (win,q)
def load(fn,n):
    g={0:set(),1:set()}
    for line in open(fn):
        t=line.split()
        if 'E' in t or len(t)!=n+1: continue
        g[int(t[0])].add(tuple(int(v) for v in t[1:]))
    return g
if __name__=='__main__':
    K=int(sys.argv[1]); n=int(sys.argv[2]); fn=sys.argv[3]; n0=int(sys.argv[4])
    g=load(fn,n)
    L=NSide(K,n,g[0],None); R=NSide(K,n,g[1],None); T=parse(M)
    s,left,right=concrete(n0)
    st=(s,L.abs(left),R.abs(right)); print('start',st is not None and None not in st)
    seen,bad,res=search(L,R,T,[st])
    kinds={}
    for b in bad: kinds[b[0]]=kinds.get(b[0],0)+1
    print(res,'configs',len(seen),kinds)
    if bad:
        b=[x for x in bad if x[0]=='HALT'] or bad
        b=b[0]
        for c in path(seen,b[1])[-30:]:
            s,(lw,lq),(rw,rq)=c
            print('  ',chr(65+s),'L',lq,''.join(map(str,lw[::-1])),'|',''.join(map(str,rw)),rq)
