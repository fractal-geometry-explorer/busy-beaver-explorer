"""Closure check of candidate counter-word languages (DFAs over reversed word + left marker 2) under within-phase sweeps."""
import sys,pickle,collections,functools
sys.path.insert(0,'/tmp/inv/cl')
import gfp, rel
from fix import tiles
gfp.BIGONLY=True
A=3
class D3:
    def __init__(s,d,F,i=0): s.d=d; s.F=set(F); s.i=i
    def run(s,q,ws):
        for a in ws:
            q=s.d[q][a]
        return q
    def acc(s,w): return s.run(s.i,list(reversed(w))+[2]) in s.F
def minimize3(D):
    reach={D.i}; st=[D.i]
    while st:
        q=st.pop()
        for a in range(A):
            r=D.d[q][a]
            if r not in reach: reach.add(r); st.append(r)
    rl=sorted(reach); part={q:int(q in D.F) for q in rl}
    while True:
        ids={}; new={q:ids.setdefault((part[q],)+tuple(part[D.d[q][a]] for a in range(A)),len(ids)) for q in rl}
        if len(ids)==len(set(part.values())): part=new; break
        part=new
    rep={}
    for q in rl: rep.setdefault(part[q],q)
    order={part[D.i]:0}; st=[part[D.i]]; i=0
    while i<len(st):
        p=st[i]; i+=1
        for a in range(A):
            r=part[D.d[rep[p]][a]]
            if r not in order: order[r]=len(order); st.append(r)
    delta=[None]*len(order); F=set()
    for p,k in order.items():
        delta[k]=[order[part[D.d[rep[p]][a]]] for a in range(A)]
        if rep[p] in D.F: F.add(k)
    return D3(delta,F,0)
def product3(X,Y,op):
    idx={(X.i,Y.i):0}; st=[(X.i,Y.i)]; delta=[]; F=set(); i=0
    while i<len(st):
        a,b=st[i]; row=[]
        for s in range(A):
            t=(X.d[a][s],Y.d[b][s])
            if t not in idx: idx[t]=len(st); st.append(t)
            row.append(idx[t])
        delta.append(row)
        if op(a in X.F, b in Y.F): F.add(i)
        i+=1
    return D3(delta,F,0)
def shortest(D):
    from collections import deque
    prev={D.i:None}; dq=deque([D.i])
    while dq:
        q=dq.popleft()
        if q in D.F:
            path=[];x=q
            while prev[x] is not None: x,a=prev[x]; path.append(a)
            path=path[::-1]  # symbols read in order (reversed word then 2)
            assert path and path[-1]==2
            return ''.join(map(str,reversed(path[:-1])))
        for a in range(A):
            r=D.d[q][a]
            if r not in prev: prev[r]=(q,a); dq.append(r)
    return None
PADMAX=40; ZCAP=60; DIRECTZERO=False
def pre3(target_of, tag):
    """DFA over reversed canonical words + marker: words whose within-phase sweep (K huge) has successor
    tag t' with target_of(t') a D3 (None = reject) and w' accepted by it."""
    Ka,Za=tag; Kc,Zc=gfp.conc(Ka),gfp.conc(Za)
    starts=set()
    TG={}
    def tgt(key):
        if key not in TG:
            Ds=[target_of(t) for t in key]
            if any(d is None for d in Ds): TG[key]=None
            else:
                D=Ds[0]
                for E in Ds[1:]: D=minimize3(product3(D,E,lambda a,b:a and b))
                TG[key]=D
        return TG[key]
    def feed(D,q,pz,a2):
        # output symbol a2 with pending zeros pz
        if DIRECTZERO: return (D.d[q][a2],0)
        if a2==0:
            if pz+1>ZCAP: return None
            return (q,pz+1)
        q=D.run(q,[0]*pz+[1]); return (q,0)
    for cs,sc,K2,Z2 in gfp.right(Kc,Zc):
        if sc and sc[-1]==0:
            ss=gfp.succ(tag,K2,Z2,0)
            if not ss: continue
            key=tuple(sorted(ss)); D=tgt(key)
            if D is None: continue
            st=(D.i,0)
            for a2 in reversed(sc): st=feed(D,st[0],st[1],a2)
            starts.add((cs,('T',key),st[0],st[1]))
        else:
            starts.add((cs,('O',K2,Z2,0),None,0))
    def adv(mode,q,pz,a2):
        if mode[0]=='T':
            r=feed(tgt(mode[1]),q,pz,a2)
            return None if r is None else (mode,r[0],r[1])
        _,K2,Z2,j=mode
        if a2==1:
            j2=j+1 if not isinstance(j,tuple) and j+1<gfp.JCAP else ('big',((j[1] if isinstance(j,tuple) else j)+1)%gfp.MOD)
            return (('O',K2,Z2,j2),None,0)
        ss=gfp.succ(tag,K2,Z2,j)
        if not ss: return None
        key=tuple(sorted(ss)); D=tgt(key)
        if D is None: return None
        return (('T',key),D.d[D.i][0],0) if DIRECTZERO else (('T',key),D.i,1)
    def finish(mode,q,pz):
        if mode[0]=='T':
            D=tgt(mode[1]); return D is not None and D.d[q][2] in D.F
        _,K2,Z2,j=mode
        ss=gfp.succ(tag,K2,Z2,j)
        if not ss: return False
        D=tgt(tuple(sorted(ss)))
        return D is not None and D.d[D.i][2] in D.F
    def step(X,a):
        Y=set()
        for cs,mode,q,pz in X:
            if cs=='DONE':
                r=adv(mode,q,pz,a)
                if r: Y.add(('DONE',)+r)
                continue
            for (a2,lcs,h) in tiles(a,cs):
                if h: continue
                r=adv(mode,q,pz,a2)
                if r: Y.add(('DONE' if lcs==() else lcs,)+r)
        return frozenset(Y)
    @functools.lru_cache(maxsize=None)
    def accept_end(X):
        # run out the left pad (virtual zeros, outputs are leading so ignored after the last 1)
        cur=X
        for _ in range(PADMAX):
            if any(c[0]=='DONE' and finish(c[1],c[2],c[3]) for c in cur): return True
            nxt=set()
            for c in cur:
                if c[0]=='DONE': continue
                nxt|=step([c],0)
            cur=frozenset(x for x in nxt)
            if not cur: return False
        return False
    init=frozenset(starts)
    idx={init:0}; st=[init]; delta=[]; F=set(); i=0
    DEAD=None
    while i<len(st):
        X=st[i]; row=[]
        for a in (0,1):
            Y=step(X,a)
            if Y not in idx: idx[Y]=len(st); st.append(Y)
            row.append(idx[Y])
        # marker: go to accept sink or reject sink
        row.append(-1 if accept_end(X) else -2)
        delta.append(row); i+=1
        if i>300000: raise RuntimeError('too big')
    n=len(delta); acc_s=n; rej_s=n+1
    for row in delta:
        row[2]=acc_s if row[2]==-1 else rej_s
    delta.append([rej_s,rej_s,rej_s]); delta.append([rej_s,rej_s,rej_s])
    return minimize3(D3(delta,{acc_s},0))
def gram_dfa(grams,m):
    # grams over [2]+w+[3] (2 = left end, 3 = block); DFA reads reversed w then 2.
    idx={}; st=[]; delta=[]
    def get(s):
        if s not in idx: idx[s]=len(st); st.append(s); delta.append(None)
        return idx[s]
    dead=get('DEAD'); acc=get('ACC'); start=get((3,))
    i=0
    while i<len(st):
        s=st[i]
        if s in ('DEAD','ACC'): delta[i]=[dead]*3; i+=1; continue
        row=[]
        for a in (0,1,2):
            ns=(a,)+s
            okk=True
            if len(ns)>=m:
                okk = ns[:m] in grams; ns=ns[:m-1]
            else:
                # short word: whole string must be a prefix-gram; check the window as a substring of some gram start
                okk = (a!=2) or any(g[:len(ns)]==ns for g in grams)
            if not okk: row.append(dead); continue
            row.append(acc if a==2 else get(ns))
        delta[i]=row; i+=1
    return minimize3(D3(delta,{acc},start))
