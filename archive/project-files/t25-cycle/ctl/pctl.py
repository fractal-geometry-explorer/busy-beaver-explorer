"""Product closed tape languages: each side = (window of K nearest cells, class of the rest under an inward DFA)."""
import sys, collections
H=2
M=[[(1,1,1),None],[(0,1,2),(0,-1,5)],[(1,-1,3),(0,1,4)],[(1,1,2),(0,-1,1)],[(1,1,3),(1,1,0)],[(1,-1,1),(0,-1,2)]]
class Dfa:
    def __init__(self, d0, delta):
        self.d0=d0; self.delta=delta
        # reachable states
        S={d0}; todo=[d0]; self.pre=collections.defaultdict(list)
        while todo:
            d=todo.pop()
            for x in (0,1):
                e=delta(d,x)
                if e is None: continue
                self.pre[e].append((x,d))
                if e not in S: S.add(e); todo.append(e)
        self.states=S
def canon(w, empty):
    w=list(w)
    if empty:
        i=len(w)-1
        while i>=0 and w[i] in (0,H): w[i]=H; i-=1
    for i in range(len(w)-1,0,-1):
        if w[i]==H and w[i-1]==0: w[i-1]=H
    return tuple(w)
class Side:
    def __init__(self, D, K): self.D=D; self.K=K
    def pops(self, q):
        w,d=q; out=[]
        x=0 if w[0]==H else w[0]
        if d==self.D.d0:
            out.append((x,(canon(w[1:]+(H,),True),d)))
        else:
            for y,d2 in self.D.pre[d]:
                out.append((x,(canon(w[1:]+(y,), d2==self.D.d0), d2)))
        return out
    def push(self, q, x):
        w,d=q; c=w[-1]
        if c==H: return (canon((x,)+w[:-1],True), d)
        d2=self.D.delta(d,c)
        if d2 is None: return None
        return (canon((x,)+w[:-1],False), d2)
def search(DL, DR, K, limit=2_000_000, verbose=True):
    L=Side(DL,K); R=Side(DR,K)
    b=((H,)*K, None)
    start=(0,((H,)*K,DL.d0),((H,)*K,DR.d0))
    seen={start}; todo=collections.deque([start]); halts=[]; esc=[]
    parent={start:None}
    while todo:
        c=todo.popleft(); s,ql,qr=c
        for x,qr2 in R.pops(qr):
            t=M[s][x]
            if t is None: halts.append(c); continue
            w,d,s2=t
            outs=[]
            if d==1:
                p=L.push(ql,w)
                if p is None: esc.append(('L',c)); continue
                outs.append((s2,p,qr2))
            else:
                p1=R.push(qr2,w)
                if p1 is None: esc.append(('R',c)); continue
                for y,ql2 in L.pops(ql):
                    p0=R.push(p1,y)
                    if p0 is None: esc.append(('R',c)); continue
                    outs.append((s2,ql2,p0))
            for n in outs:
                if n not in seen:
                    seen.add(n); parent[n]=c; todo.append(n)
                    if len(seen)>limit: return 'LIMIT',seen,halts,parent
        if halts: return 'HALT',seen,halts,parent
    return ('CLOSED' if not esc else 'ESC'),seen,halts,parent
def show(q):
    w,d=q; return ''.join('#' if c==H else str(c) for c in w)+'/'+str(d)
