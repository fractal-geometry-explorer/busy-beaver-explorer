# post* with one side an RLE-token DFA (observed transitions only), other side exact; witness extraction + lie report
import sys,re
from collections import deque
M="1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC"
def setup(SIDE,K_,CAP_,words=None):
    global mir,T,WORDS,K,CAP,memo
    mir = SIDE=='R'; K=K_; CAP=CAP_; memo={}
    T={}
    for i,g in enumerate(M.split('_')):
        for y in (0,1):
            s=g[3*y:3*y+3]
            T[(i,y)]=None if s[2]=='-' else (int(s[0]),(1 if s[1]=='R' else -1)*(-1 if mir else 1),'ABCDEF'.index(s[2]))
    WORDS=words if words is not None else ([(0,1,1),(1,1,1)] if mir else [(1,1,0),(1,1,1)])
def lit_of(t):
    out=[]
    for x in t:
        if x=='#': continue
        if isinstance(x,tuple): out+= list(WORDS[x[0]])*x[1]
        else: out.append(x)
    return out
def tok(lit,blank):
    p=0; o=[]
    if blank:
        while p<len(lit) and lit[p]==0: p+=1
        o.append('#')
    while p<len(lit):
        hit=False
        for wi,w in enumerate(WORDS):
            n=0; lw=len(w)
            while tuple(lit[p+n*lw:p+n*lw+lw])==w: n+=1
            if n:
                tot=n
                if o and isinstance(o[-1],tuple) and o[-1][0]==wi: tot+=o.pop()[1]
                o.append((wi,min(tot,CAP))); p+=lw*n; hit=True; break
        if not hit: o.append(lit[p]); p+=1
    return tuple(o[-K:])
def push(t,a):
    k=(t,a)
    if k not in memo: memo[k]=tok(lit_of(t)+[a], bool(t) and t[0]=='#')
    return memo[k]
def absof(lit):
    t=('#',)
    for a in lit: t=push(t,a)
    return t
def show(t): return ' '.join('#' if x=='#' else (str(x) if not isinstance(x,tuple) else '(%s)^%d%s'%(''.join(map(str,WORDS[x[0]])),x[1],'+' if x[1]==CAP else '')) for x in t)
BOT='$'; EPS='e'
def poststar(A0,E0,q0,stop_at_halt=True,maxrel=10**8):
    """A0: abstract content far..near (list); E0: exact content, head cell first then away from head."""
    B0=('#',)
    allowed=set(); pre={}; pend={}
    rel={}; out={}; epsin={}; trans=deque()
    def add(t,why): trans.append((t,why))
    def emit2(p2,a,w,q,why):
        qm=('m',p2,a)
        add((p2,a,qm),why)
        t2=(qm,w,q)
        if t2 not in rel:
            rel[t2]=why; out.setdefault(qm,[]).append((w,q))
            for p3 in epsin.get(qm,[]): add((p3,w,q),('eps',(p3,EPS,qm),t2))
    def allow(p,a):
        if (p,a) in allowed: return
        allowed.add((p,a)); d=push(p,a); pre.setdefault(d,[]).append((p,a))
        for (s2,w,q,t0) in pend.get(d,[]): emit2(('c',p,s2),a,w,q,('push',t0))
    allow(B0,0)
    d=B0
    for a in A0: allow(d,a); d=push(d,a)
    c0=('c',d,q0); prev=c0
    for i,x in enumerate(E0):
        nx=('i',i); add((prev,x,nx),('init',)); prev=nx
    add((prev,BOT,'F'),('init',))
    halts=[]
    while trans:
        t,why=trans.popleft()
        if t in rel: continue
        rel[t]=why; p,g,q=t
        if len(rel)>maxrel: break
        if g!=EPS:
            out.setdefault(p,[]).append((g,q))
            if p[0]=='c':
                _,d,s=p
                if g==BOT: emit2(p,0,BOT,q,('bot',t))
                else:
                    tr=T[(s,g)]
                    if tr is None:
                        halts.append(t)
                        if stop_at_halt: break
                    else:
                        w,dd,s2=tr
                        if dd==1:
                            allow(d,w); add((('c',push(d,w),s2),EPS,q),('pop',t))
                        else:
                            pend.setdefault(d,[]).append((s2,w,q,t))
                            for (pp,a) in list(pre.get(d,[])): emit2(('c',pp,s2),a,w,q,('push',t))
        else:
            epsin.setdefault(q,[]).append(p)
            for (g2,q2) in list(out.get(q,[])): add((p,g2,q2),('eps',t,(q,g2,q2)))
    return dict(rel=rel,out=out,halts=halts,allowed=allowed,pre=pre)
def witness(R,t):
    rel,out=R['rel'],R['out']
    # path from t[2] to F
    par={t[2]:None}; dq=deque([t[2]])
    while dq:
        x=dq.popleft()
        if x=='F': break
        for (g,y) in out.get(x,[]):
            if g!=EPS and y not in par: par[y]=(x,g); dq.append(y)
    path=[]; x='F'
    while par[x] is not None:
        px,g=par[x]; path.append((px,g,x)); x=px
    path=[t]+path[::-1]
    confs=[]
    def conf(path): return (path[0][0],[g for (_,g,_) in path])
    confs.append(conf(path)); guard=0
    while True:
        guard+=1
        if guard>10**6: print('witness loop'); break
        t1=path[0]; r=rel[t1]
        if r[0]=='init': break
        if r[0]=='eps':
            teps,tA=r[1],r[2]; t0=rel[teps][1]
            path=[t0,tA]+path[1:]; confs.append(conf(path))
        elif r[0] in ('push','bot'):
            t2=path[1]; r2=rel[t2]; t0=r2[1]
            path=[t0]+path[2:]
            if r2[0]=='push': confs.append(conf(path))
        else: raise Exception(r)
    return confs[::-1]
def report(confs,A0,maxshow=60,quiet=False):
    real=list(A0); lies=[]
    for i in range(1,len(confs)):
        (c,st),(pc,pst)=confs[i],confs[i-1]
        _,d,s=c; _,pd,ps=pc
        w,dd,_=T[(ps,pst[0] if pst[0]!=BOT else 0)]
        if dd==1: real.append(w)
        else:
            if real: real.pop()
        if absof(real)!=d:
            ex=''.join(str(x) for x in st if x!=BOT)
            lies.append((i,'ABCDEF'[s],ex,show(absof(real)),show(d)))
            real=lit_of(d)
    if not quiet:
        print('path length',len(confs),'lies',len(lies))
        for l in lies[:maxshow]:
            print('LIE at %d: state %s exact(head first) %s\n      real  %s\n      claim %s'%l)
    return lies
if __name__=='__main__':
    SIDE=sys.argv[1]; setup(SIDE,int(sys.argv[2]),int(sys.argv[3])); WALL=sys.argv[4]; NB=int(sys.argv[5])
    wall=[int(c) for c in WALL]; blk=[1,1,0]*NB+[1]
    if mir: A0=blk[::-1]; E0=[0]+wall[::-1]
    else: A0=wall; E0=[0]+blk
    R=poststar(A0,E0,0)
    print('rel',len(R['rel']),'allowed',len(R['allowed']),'halts',len(R['halts']))
    if R['halts']:
        confs=witness(R,R['halts'][0]); report(confs,A0)
