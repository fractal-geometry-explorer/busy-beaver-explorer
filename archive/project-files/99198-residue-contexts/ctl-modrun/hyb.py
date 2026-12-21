"""Hybrid closed tape language: each side = exact window of K cells next to the head + inward DFA of the rest
(the DFA counts 1-runs exactly up to C, then mod 3, and restricts closed runs to an allowed set)."""
import sys
from collections import deque
from modctl import parse, M, concrete
def build(C, allowed, single0=True):
    def nxt(n): return n+1 if n<=C else C+1+((n-C)%3)
    def okc(q): return (q in allowed) if q<=C else (('b%d'%(q%3)) in allowed)
    def step(q,x):
        if q=='B': return 'B' if x==0 else 1
        if q=='ZZ': return None
        if q=='Z':
            if x==0: return 'ZZ' if single0 else 'Z'
            return 1
        if x==1: return nxt(q)
        return 'Z' if okc(q) else None
    states=['B']; delta={}; todo=['B']; seen={'B'}
    while todo:
        a=todo.pop()
        for x in (0,1):
            b=step(a,x)
            if b is None: continue
            delta[(a,x)]=b
            if b not in seen: seen.add(b); todo.append(b)
    pred={}
    for (a,x),b in delta.items(): pred.setdefault(b,[]).append((x,a))
    return delta,pred
class Side:
    def __init__(self,K,C,allowed,single0=True):
        self.K=K; self.delta,self.pred=build(C,allowed,single0)
    def push(self,st,w):
        win,q=st
        nw=(w,)+win[:-1]; ev=win[-1]
        q2=self.delta.get((q,ev))
        if q2 is None: return None
        # canonical: if q2=='B' and window all zeros beyond... keep as is
        return (nw,q2)
    def pops(self,st):
        win,q=st
        out=[]
        for y,q2 in self.pred.get(q,[]):
            out.append((win[0],(win[1:]+(y,),q2)))
        if q=='B': out.append((win[0],(win[1:]+(0,),'B')))
        return out
    def abs(self,cells):
        K=self.K; cells=list(cells)+[0]*K
        win=tuple(cells[:K]); rest=cells[K:]
        while rest and rest[-1]==0: rest.pop()
        q='B'
        for x in reversed(rest):
            q=self.delta.get((q,x))
            if q is None: return None
        return (win,q)
def search(L,R,T,starts,limit=3*10**6):
    seen={s:None for s in starts}; todo=deque(starts); bad=[]
    while todo:
        c=todo.popleft(); s,l,r=c
        for x,r2 in R.pops(r):
            t=T[s][x]
            if t is None: bad.append(('HALT',c)); continue
            w,d,s2=t
            if d==1:
                l2=L.push(l,w)
                if l2 is None: bad.append(('Lpush',c,x)); continue
                outs=[(s2,l2,r2)]
            else:
                outs=[]
                r3=R.push(r2,w)
                if r3 is None: bad.append(('Rpush',c,x)); continue
                for y,l2 in L.pops(l):
                    r4=R.push(r3,y)
                    if r4 is None: bad.append(('Rpush2',c,x)); continue
                    outs.append((s2,l2,r4))
            for n in outs:
                if n not in seen:
                    seen[n]=(c,x); todo.append(n)
        if len(seen)>limit: return seen,bad,'LIMIT'
    return seen,bad,'DONE'
def path(seen,c):
    out=[]
    while c is not None:
        out.append(c); p=seen.get(c); c=p[0] if p else None
    return out[::-1]
if __name__=='__main__':
    K=int(sys.argv[1]); C=int(sys.argv[2]); la=eval(sys.argv[3]); ra=eval(sys.argv[4]); n0=int(sys.argv[5])
    L=Side(K,C,la); R=Side(K,C,ra); T=parse(M)
    s,left,right=concrete(n0)
    st=(s,L.abs(left),R.abs(right)); print('start',st)
    seen,bad,res=search(L,R,T,[st])
    print(res,'configs',len(seen),'bad',len(bad))
    kinds={}
    for b in bad: kinds[b[0]]=kinds.get(b[0],0)+1
    print(kinds)
    if bad:
        b=bad[0]; print(b)
        for c in path(seen,b[1])[-30:]:
            s,(lw,lq),(rw,rq)=c
            print('  ',chr(65+s),'L',lq,''.join(map(str,lw[::-1])),'|',''.join(map(str,rw)),rq)
