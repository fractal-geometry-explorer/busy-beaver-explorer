import sys, itertools
from collections import deque
TM="1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB"
NS=6
tr={}
for i,g in enumerate(TM.split('_')):
    for r in range(2):
        s=g[3*r:3*r+3]
        if s[0]!='-': tr[(i,r)]=(int(s[0]),'R' if s[1]=='R' else 'L',ord(s[2])-65)
NA=2+2*NS
def H(s,x): return 2+2*s+x
HALTSYM=[H(s,x) for s in range(NS) for x in range(2) if (s,x) not in tr]

class DFA:
    def __init__(self,trans,acc):
        self.t=trans; self.acc=acc  # trans: list of lists len NA, -1 missing; start 0
    def n(self): return len(self.t)

def determinize(start, step, accf):
    # start: frozenset; step(S,c)->frozenset; accf(S)->bool
    idx={start:0}; order=[start]; trans=[]; acc=set()
    i=0
    while i<len(order):
        S=order[i]; row=[-1]*NA
        for c in range(NA):
            T=step(S,c)
            if T:
                if T not in idx: idx[T]=len(order); order.append(T)
                row[c]=idx[T]
        trans.append(row)
        if accf(S): acc.add(i)
        i+=1
    return DFA(trans,acc)

def trim(d):
    n=d.n()
    # coreachable
    rev=[[] for _ in range(n)]
    for q in range(n):
        for c in range(NA):
            r=d.t[q][c]
            if r>=0: rev[r].append(q)
    co=set(d.acc); dq=deque(d.acc)
    while dq:
        q=dq.popleft()
        for p in rev[q]:
            if p not in co: co.add(p); dq.append(p)
    if 0 not in co: return DFA([[-1]*NA],set())
    reach=[0]; seen={0}; i=0
    while i<len(reach):
        q=reach[i]; i+=1
        for c in range(NA):
            r=d.t[q][c]
            if r>=0 and r in co and r not in seen: seen.add(r); reach.append(r)
    m={q:j for j,q in enumerate(reach)}
    t=[[m[d.t[q][c]] if d.t[q][c] in m else -1 for c in range(NA)] for q in reach]
    return DFA(t,{m[q] for q in d.acc if q in m})

def moore(d, init, rounds=None):
    # init: list of class labels per state; returns labels after refinement (rounds None => to fixpoint)
    lab=list(init); n=d.n(); r=0
    while True:
        if rounds is not None and r>=rounds: return lab
        sig={}
        new=[0]*n
        for q in range(n):
            key=(lab[q],)+tuple(lab[d.t[q][c]] if d.t[q][c]>=0 else -1 for c in range(NA))
            if key not in sig: sig[key]=len(sig)
            new[q]=sig[key]
        r+=1
        if len(set(new))==len(set(lab)):
            return new
        lab=new

def canon(d):
    # canonical renumbering by BFS from 0
    order=[0]; m={0:0}; i=0
    while i<len(order):
        q=order[i]; i+=1
        for c in range(NA):
            r=d.t[q][c]
            if r>=0 and r not in m: m[r]=len(order); order.append(r)
    t=[[m[d.t[q][c]] if d.t[q][c]>=0 else -1 for c in range(NA)] for q in order]
    return DFA(t,{m[q] for q in d.acc if q in m})

def minimize(d):
    d=trim(d)
    lab=moore(d,[1 if q in d.acc else 0 for q in range(d.n())])
    return quotient_det(d,lab)

def quotient_det(d,lab):
    # lab is a congruence: produce DFA
    k=max(lab)+1; t=[[-1]*NA for _ in range(k)]; acc=set()
    for q in range(d.n()):
        for c in range(NA):
            r=d.t[q][c]
            if r>=0: t[lab[q]][c]=lab[r]
        if q in d.acc: acc.add(lab[q])
    # start must be 0
    dd=DFA(t,acc)
    # renumber so start=lab[0]
    perm=list(range(k)); s=lab[0]; perm[0],perm[s]=perm[s],perm[0]
    inv={perm[i]:i for i in range(k)}
    t2=[[inv[dd.t[perm[i]][c]] if dd.t[perm[i]][c]>=0 else -1 for c in range(NA)] for i in range(k)]
    return canon(DFA(t2,{inv[a] for a in acc}))

def phases(d):
    # 0 = before head (reachable by 0/1 only from start), 1 = after
    before={0}; dq=[0]
    while dq:
        q=dq.pop()
        for c in (0,1):
            r=d.t[q][c]
            if r>=0 and r not in before: before.add(r); dq.append(r)
    return [0 if q in before else 1 for q in range(d.n())]

def alpha(d,k):
    ph=phases(d)
    init=[ph[q]*2+(1 if q in d.acc else 0) for q in range(d.n())]
    lab=moore(d,init,k)
    # quotient NFA -> determinize
    cls={}
    for q in range(d.n()): cls.setdefault(lab[q],[]).append(q)
    nt={}
    for L,qs in cls.items():
        for c in range(NA):
            nt[(L,c)]=frozenset(lab[d.t[q][c]] for q in qs if d.t[q][c]>=0)
    accL={lab[q] for q in d.acc}
    D=determinize(frozenset([lab[0]]), lambda S,c: frozenset().union(*[nt[(L,c)] for L in S]), lambda S: bool(S & accL))
    return minimize(D)

def post_union(d):
    T=d.t
    def dl(q,c): return T[q][c] if q>=0 else -1
    Rmoves=[(s,x,w,s2) for (s,x),(w,dd,s2) in tr.items() if dd=='R']
    Lmoves=[(s,x,w,s2) for (s,x),(w,dd,s2) in tr.items() if dd=='L']
    def step(S,c):
        out=set()
        for st in S:
            tag=st[0]
            if tag=='M':
                r=T[st[1]][c]
                if r>=0: out.add(('M',r))
            elif tag=='1':
                if c<2:
                    r=T[st[1]][c]
                    if r>=0: out.add(('1',r))
            elif tag=='0':
                q=st[1]
                if c<2:
                    r=T[q][c]
                    if r>=0: out.add(('0',r))
                    for (s,x,w,s2) in Rmoves:
                        if w==c:
                            q1=T[q][H(s,x)]
                            if q1>=0: out.add(('R',q1,s2))
                else:
                    s2c=(c-2)//2; y=(c-2)%2
                    qy=T[q][y]
                    if qy>=0:
                        for (s,x,w,s2) in Lmoves:
                            if s2==s2c:
                                q2=T[qy][H(s,x)]
                                if q2>=0: out.add(('L',q2,w))
            elif tag=='R':
                q1,s2=st[1],st[2]
                if c>=2 and (c-2)//2==s2:
                    y=(c-2)%2; r=T[q1][y]
                    if r>=0: out.add(('1',r))
            elif tag=='L':
                q2,w=st[1],st[2]
                if c==w: out.add(('1',q2))
        return frozenset(out)
    acc=d.acc
    D=determinize(frozenset([('M',0),('0',0)]), step, lambda S: any((st[0] in 'M1') and st[1] in acc for st in S))
    return minimize(D)

def same(a,b):
    a=canon(a); b=canon(b)
    return a.t==b.t and a.acc==b.acc

def halts(d):
    return any(d.t[q][h]>=0 for q in range(d.n()) for h in HALTSYM)

def start_dfa():
    # 0* (A,0) 0*
    t=[[-1]*NA,[-1]*NA]
    t[0][0]=0; t[0][H(0,0)]=1; t[1][0]=1
    return DFA(t,{1})

def run(k,maxit=10000,verbose=True):
    d=start_dfa()
    for it in range(maxit):
        e=alpha(post_union(d),k)
        if halts(e):
            if verbose: print("k=%d it=%d HALT reachable, size %d"%(k,it,e.n())); 
            return None
        if same(e,d):
            if verbose: print("k=%d FIXPOINT at it=%d size %d"%(k,it,d.n()))
            return d
        d=e
        if verbose and it%20==0: print(" it",it,"size",d.n(),flush=True)
    return None

if __name__=="__main__":
    for k in range(int(sys.argv[1]),int(sys.argv[2])+1):
        r=run(k)
        if r:
            import pickle; pickle.dump((r.t,r.acc),open('cert_k%d.pkl'%k,'wb')); break
