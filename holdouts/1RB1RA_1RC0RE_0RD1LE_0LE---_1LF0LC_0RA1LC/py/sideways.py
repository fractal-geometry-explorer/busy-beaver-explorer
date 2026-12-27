"""Sideways closure from the start set L0 (decode/FRONTS-PUSHDOWN.md, "Every packing of fronts and walls").

For each state q of the cell automaton of L0, Lam[q] is a set of streams: everything that can cross the boundary on
the left of a cell of kind q, trip after trip, trips that do not reach it left out. It is closed under "cell reads
its left stream, sends a right stream"; hist() enlarges it by remembering only the last K trips. If it closes
without an error, no word of L0 ever halts. It has not closed without an error for any setting tried.

Letters: 'a'..'f' head goes right, first crossing of this trip; 'A'..'F' goes right again in the same trip;
'<A'..'<F' head comes back left. A return is allowed when G, an exact unrolling KG cells deep of the right side, allows it.
Errors: HALT; a trip leaving the left end in a state other than F; more than LONG crossings of a boundary in one trip.

  python3 sideways.py KG K             the closure from L0 (4 2: possible halt in round 22, 5 seconds)
  python3 sideways.py controls N       N short words that halt within 20,000 steps: none may be reported as closed
"""
import sys,time
TM='1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC';START='F';LONG=12
def table(tm):
    R={}
    for i,p in enumerate(tm.split('_')):
        for b in (0,1):
            x=p[3*b:3*b+3];R['ABCDEF'[i],b]=None if x[2]=='-' else (int(x[0]),x[1],x[2])
    return R
def det(init,step,limit=200000):
    cache={}
    def st(x):
        if x not in cache:cache[x]=tuple(step(x))
        return cache[x]
    def clo(S):
        S=set(S);f=list(S)
        while f:
            for l,y in st(f.pop()):
                if l=='' and y not in S:S.add(y);f.append(y)
        return frozenset(S)
    s0=clo(init);ids={s0:0};q=[s0];tr=[]
    for S in q:
        m={}
        for x in S:
            for l,y in st(x):
                if l:m.setdefault(l,set()).add(y)
        d={}
        for l,T in m.items():
            c=clo(T)
            if c not in ids:
                ids[c]=len(q);q.append(c)
                if len(q)>limit:raise MemoryError
            d[l]=ids[c]
        tr.append(d)
    return mini(tr)
def mini(tr):
    n=len(tr);c=[0]*n;k=1
    while True:
        m={};c=[m.setdefault((c[i],tuple(sorted((l,c[y]) for l,y in tr[i].items()))),len(m)) for i in range(n)]
        if len(m)==k:break
        k=len(m)
    rep={}
    for i in range(n):rep.setdefault(c[i],i)
    num={c[0]:0};q=[c[0]];out=[]
    for a in q:
        d={}
        for l in sorted(tr[rep[a]]):
            y=c[tr[rep[a]][l]]
            if y not in num:num[y]=len(q);q.append(y)
            d[l]=num[y]
        out.append(d)
    return out
NEW='abcdef';ST='ABCDEF'
def cell(R,b,letter,new):
    """head enters a cell holding b with this incoming letter; (written bit, outgoing letter) or None = halt. new: trip has not crossed right yet"""
    t=R[letter[-1].upper(),b]
    if t is None:return None
    w,m,q=t
    return w,('<'+q if m=='L' else q.lower() if new else q)
def solve(tm,Q,KG,K,maxit=300,verbose=True):
    R=table(tm);t0=time.time()
    ANY=[{**{l:1 for l in NEW}},{**{'<'+l:2 for l in ST}},{**{l:1 for l in NEW+ST}}]  # right, left, right ...
    G={q:ANY for q in Q};GL=ANY
    def back(tg):
        # x=(k,b,g,mode,new): mode 'i' head is on the left; else ('L',y) about to leave left / ('R',z) about to go right / 'w' head on the right
        def step(x):
            k,b,g,mo,new=x;A=tg[k][1]
            def enter(l,new,g):
                o=cell(R,b,l,new)
                if o is None:return None
                w,z=o
                return (k,w,g,z,new)
            if mo=='i':
                for l in NEW+(ST if x[4]!='first' else ''):
                    y=enter(l,True if l in NEW else new,g)
                    yield l,(y if y else (k,b,g,'dead',new))
            elif mo=='dead':return
            elif mo[0]=='<': yield mo,(k,b,g,'i',new)
            elif mo=='w':
                for l,g2 in A[g].items():
                    if l[0]=='<':
                        y=enter(l,False,g2)
                        if y:yield '',y
            else:
                if mo in A[g]:yield '',(k,b,A[g][mo],'w',False)
        return det([(k,t[0],t[2],'i','first') for k,t in enumerate(tg)],step)
    for d in range(KG):
        N={q:back([(b,G[q2],0) for b,q2 in Q[q].items()]) for q in Q}
        g1=GL[GL[0]['f']].get('<F')
        GL=back([(0,G['c0'],0)]+([(0,GL,g1)] if g1 is not None else []));G=N
        if verbose:print('  right depth',d+1,max(map(len,G.values())),len(GL),'%.1fs'%(time.time()-t0),flush=True)
    err=set()
    def image(srcs,Gm,g0=0):
        def step(x):
            k,p,b,g,mo,new=x;A=srcs[k][0]
            def enter(l,p,new,g):
                o=cell(R,b,l,new)
                if o is None:err.add('HALT');return None
                return (k,p,o[0],g,o[1],new)
            if mo=='i':
                for l,p2 in A[p].items():
                    if l[0]!='<':
                        y=enter(l,p2,l in NEW or new,g)
                        if y:yield '',y
            elif mo[0]=='<':
                if mo in A[p]:yield '',(k,A[p][mo],b,g,'i',new)
            elif mo=='w':
                for l,g2 in Gm[g].items():
                    if l[0]=='<':
                        yield l,(k,p,b,g2,('back',l),False)
            elif mo[0]=='back':
                y=enter(mo[1],p,False,g)
                if y:yield '',y
            else:
                if mo in Gm[g]:yield mo,(k,p,b,Gm[g][mo],'w',False)
                else:err.add('G not input-enabled '+mo)
        return [(k,s[1],s[2],g0,'i',True) for k,s in enumerate(srcs)],step
    def union(cur,im):
        ini,step=im
        def st2(x):
            if x[0]=='c':
                for l,y in cur[x[1]].items():yield l,('c',y)
            else:yield from step(x)
        return det([('c',0)]+ini,st2)
    def hist(A,k):
        s0=((),'');seen={(0,s0)};f=[(0,s0)];tr={s0:{}}
        while f:
            x,(h,c)=f.pop()
            for l,y in A[x].items():
                if l in NEW:n=((h+(c,))[-k:] if c else h,l)
                else:n=(h,c+l)
                if len(n[1])>LONG:err.add('LONG')
                if len(n[1])>3*LONG:continue
                tr[h,c].setdefault(l,set()).add(n);tr.setdefault(n,{})
                if (y,n) not in seen:seen.add((y,n));f.append((y,n))
        ids={h:i for i,h in enumerate(tr)}
        return mini([{l:ids[next(iter(v))] for l,v in tr[h].items()} for h in tr])
    Lam={q:[{}] for q in Q};LL=[{}]
    pred={}
    for q in Q:
        for b,q2 in Q[q].items():pred.setdefault(q2,[]).append((q,b))
    for it in range(maxit):
        # created cell: first trip starts on it, then it gets what the cells on its left send
        g=GL[0].get('f');top=[{'f':1},{}]
        for l,g2 in GL[g].items():
            if l!='<F':err.add('left end left in '+l)
        o=det(*image([(LL,0,0)],GL,GL[g]['<F']))
        NL=[{'f':1},{'<F':2}]+[{l:y+2 for l,y in d.items()} for d in o]
        NL=union(LL,([('t',0)],lambda x,T=NL:[(l,('t',y)) for l,y in T[x[1]].items()]))
        N={q:Lam[q] for q in Q}
        N['c0']=union(Lam['c0'],image([(LL,0,0)],G['c0']))
        for q2,s in pred.items():N[q2]=union(Lam[q2],image([(Lam[q],0,b) for q,b in s],G[q2]))
        if err:break
        N={q:hist(A,K) for q,A in N.items()};NL=hist(NL,K)
        same=N==Lam and NL==LL
        Lam,LL=N,NL
        if same:break
        if time.time()-t0>95:err.add('TIME');break
    print('KG',KG,'K',K,'iter',it,'sizes',len(LL),max(map(len,Lam.values())),'errors',sorted(err) or 'NONE, closed','%.1fs'%(time.time()-t0),flush=True)
    return (not err and same),Lam,LL,G,GL
def L0():
    """cell automaton: c = 1..5, then entries 1, 3, 4, each 4 directly after an entry 1, then blanks"""
    s={'c0':{1:'c1'}}
    for k in range(1,6):s['c%d'%k]={0:'n0',**({1:'c%d'%(k+1)} if k<5 else {})}
    s.update(n0={1:'n1',0:'z'},o0={1:'o1',0:'z'},n1={0:'o0',1:'n2'},n2={1:'n3'},n3={0:'n0'},
             o1={0:'o0',1:'o2'},o2={1:'o3'},o3={0:'n0',1:'o4'},o4={0:'n0'},z={0:'z'})
    return s
def word(w):
    bits=[b for d in w for b in [1]*d+[0]];s={}
    for i,b in enumerate(bits):s['c0' if i==0 else 'w%d'%i]={b:'w%d'%(i+1)}
    s['w%d'%len(bits)]={0:'w%d'%len(bits)}
    return s
def halting_words(maxlen=5,steps=20000):
    import itertools
    R=table(TM);out=[]
    for n in range(1,maxlen+1):
        for w in itertools.product(range(5),repeat=n):
            if w[0]==0:continue
            t=dict(enumerate(b for d in w for b in [1]*d+[0]));p=-1;q=START
            for _ in range(steps):
                r=R[q,t.get(p,0)]
                if r is None:out.append(w);break
                t[p]=r[0];p+=1 if r[1]=='R' else -1;q=r[2]
    return out
if __name__=='__main__':
    if sys.argv[1]=='controls':
        import random
        words=random.Random(5).sample(halting_words(),int(sys.argv[2]));bad=0
        for w in words:
            ok,*_=solve(TM,word(w),4,2,verbose=False)
            bad+=ok
            print(w,'MISSED' if ok else 'flagged')
        print(len(words),'halting words,',bad,'missed')
        sys.exit(bad>0)
    solve(TM,L0(),int(sys.argv[1]),int(sys.argv[2]))
