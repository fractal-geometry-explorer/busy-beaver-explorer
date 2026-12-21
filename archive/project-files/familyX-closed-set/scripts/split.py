# Split fixpoint: argument = (exact front bits f, abstract body state q).  Words = f . w, w in words(q).
import sys, pickle, time
from collections import defaultdict
sys.path.insert(0,'.')
from klang import KLang
from fix import RULES, BAD
import vxrec as vx

def load_grams(files,K):
    grams=set()
    for fn in files:
        for l in open(fn):
            c,g=l.split()
            if g=='NOPARSE': continue
            g=tuple(g)
            if g[-1]=='$' or len(g)<K:
                g=g+('$',)*(K-len(g)) if len(g)<K else g
                k=g.index('$'); gp=g[:k]+('$',)*(K-k)
                for a in range(len(gp)):
                    if gp[a]=='$': break
                    grams.add((gp+('$',)*K)[a:a+K])
            else: grams.add(g)
    return grams

def generalize(grams,dist=1):
    out=set()
    import itertools
    for g in grams:
        sp=[j for j,c in enumerate(g) if c not in 'Doi']
        if not sp: out.add(g); continue
        free=[j for j,c in enumerate(g) if c in 'Doi' and min(abs(j-k) for k in sp)>dist]
        for combo in itertools.product('Doi',repeat=len(free)):
            h=list(g)
            for j,c in zip(free,combo): h[j]=c
            out.add(tuple(h))
    return out

class Split:
    def __init__(s,Lb):
        s.L=Lb
        # all body states reachable (for preimages)
        st={Lb.start}; todo=[Lb.start]; s.rep={Lb.start:''}
        from collections import deque
        todo=deque(todo)
        while todo:
            q=todo.popleft()
            for b in (0,1):
                r=Lb.step(q,b)
                if r is not None and r not in st: st.add(r); todo.append(r); s.rep[r]=str(b)+s.rep[q]
        s.bstates=st; s.pcache={}
        s.A=set(); s.rho=defaultdict(set); s.deps=defaultdict(set); s.work=[]; s.why={}
        s.tops=set(); s.newfronts=set(); s.err=None
    def bpre(s,q,u):
        return s.L.pre(q,u)
    def bpreimg(s,q,u):
        if u not in s.pcache:
            d=defaultdict(list)
            for r in s.bstates: d[s.L.pre(r,u)].append(r)
            s.pcache[u]=d
        return s.pcache[u].get(q,[])
    def concat(s,out,S,nfront):
        g,q=S
        if g:
            assert nfront==len(out), (out,S,nfront)
            return (out+g,q)
        z=s.bpre(q,out[nfront:])
        if z is None: return None
        return (out[:nfront],z)
    def addA(s,a,y):
        if a not in s.A: s.A.add(a); s.work.append(a); s.why[a]=y
    def use(s,a,p,y):
        s.addA(a,y); s.deps[a].add(p); return list(s.rho[a])
    def decomp(s,a,w):
        f,q=a
        if len(f)>=len(w):
            if f.startswith(w): return [((f[len(w):],q),len(w))]
            return []
        if not w.startswith(f): return []
        return [(('',r),len(f)) for r in s.bpreimg(q,w[len(f):])]
    def results(s,a):
        out=set()
        for w in BAD:
            if s.decomp(a,w): s.err=('BAD',w,a); return None
        for w,name in RULES:
            for S,nf in s.decomp(a,w):
                if S[0]=='' and not s.L.boundary(S[1]) and name not in ('R1','R2'):
                    s.err=('EMPTY suffix',name,a,S); return None
                def C(o,T,n=nf):
                    z=s.concat(o,T,min(n,len(o)))
                    if z is None: s.err=('result outside body language',name,a,o,T); 
                    return z
                if name=='R1': out.add(C('00',S))
                elif name=='R2': out.add(C('011',S))
                else:
                    for t in s.use(S,a,('arg',name,a)):
                        if name=='R3': out.add(C('0110',t))
                        elif name=='R5': out.add(C('01100',t))
                        elif name=='R6': out.add(C('0110110',t))
                        elif name=='R4':
                            for u in s.use(t,a,('arg2',name,a)): out.add(C('1100',u))
                        elif name=='R7':
                            n2=max(0,min(len(a[0]),7)-4)
                            if t[0] and n2!=3: s.err=('R7 split oddity',a); return None
                            x=s.concat('110',t,n2)
                            if x is None: s.err=('R7 inner outside',a,t); return None
                            for u in s.use(x,a,('arg R7b',a)): out.add(C('1100',u))
                if s.err: return None
        out.discard(None)
        return out
    LC=None
    def canon(s,n,q):
        if s.LC is None: return [(n,q)]
        if s.LC==-1:
            if len(n)>=90 or not n.startswith('0011100'): return [(n,q)]
            k=90-len(n); out=[]
            import itertools
            for u in itertools.product('01',repeat=k):
                u=''.join(u)
                for r in s.bpreimg(q,u): out.append((n+u,r))
            return out
        if len(n)>s.LC:
            z=s.L.pre(q,n[s.LC:])
            if z is None: s.err=('canon: front tail not in body',n,q); return []
            return [(n[:s.LC],z)]
        out=[]
        k=s.LC-len(n)
        import itertools
        for u in itertools.product('01',repeat=k):
            u=''.join(u)
            for r in s.bpreimg(q,u): out.append((n+u,r))
        return out
    def run(s,top,maxit=10**7):
        s.tops.add(top); s.addA(top,('top0',))
        it=0
        while s.work:
            a=s.work.pop(); it+=1
            if a[0]=='' and not s.L.boundary(a[1]): s.err=('EMPTY arg',a,s.why.get(a)); return 'EMPTY'
            r=s.results(a)
            if r is None: return 'FAIL'
            if not r<=s.rho[a]:
                s.rho[a]|=r
                for p in s.deps[a]: s.work.append(p)
            if a in s.tops:
                for (g,q) in list(s.rho[a]):
                    if not g: s.err=('top result has empty front',a,q); return 'FAIL'
                    n='0'+g
                    while n.startswith('00110'): n=n[5:]
                    for nt in s.canon(n,q):
                        if nt not in s.tops: s.tops.add(nt); s.addA(nt,('top',a)); s.work.append(a)
        return 'CLOSED'

if __name__=='__main__':
    K=int(sys.argv[1]); gfiles=sys.argv[2].split(','); R0=int(sys.argv[3])
    F='0011100'+'1100'*8+'0110'+'0'+'1'+'0110'*11+'0'
    if gfiles[0].startswith('rx:'): G=None
    elif gfiles==['generic']:
        sym='Doi63102Z'
        G=set()
        for a in sym:
            for b2 in sym+'$':
                if a in 'Doi' or b2 in 'Doi$': G.add((a,b2) if K==2 else None)
            G.add(('^',a))
        G.add(('$','$'))
    else: G=load_grams(gfiles,K)
    if len(sys.argv)>4 and G is not None and sys.argv[4]!='-': G=generalize(G,int(sys.argv[4]))
    if gfiles[0].startswith('rx:'):
        from rlang import RLang
        Lb=RLang(gfiles[0][3:])
    else:
        print('grams',len(G))
        Lb=KLang(K,G); Lb.anystart=True
    x=vx.VX(vx.M1); x.start()
    while x.round_no<R0: x.round()
    w=x.word(); m=0
    while w.startswith('00110',5*m): m+=1
    X=w[5*m:]; assert X.startswith(F)
    body=X[90:]
    q0=Lb.pre(Lb.start,body); print('body member',Lb.boundary(q0))
    S=Split(Lb); S.LC=int(sys.argv[5]) if len(sys.argv)>5 else None; t=time.time()
    res=S.run(S.canon(F,q0)[0]) if (S.LC and S.LC>0) else S.run((F,q0))
    print(res,'%.1fs'%(time.time()-t),'args',len(S.A),'tops',len(S.tops),'fronts',len(set(a[0] for a in S.A)))
    if S.err:
        print('ERR',S.err[0],S.err[1] if len(S.err)>1 and isinstance(S.err[1],str) else '')
        for z in S.err[1:]:
            if isinstance(z,tuple) and len(z)==2 and isinstance(z[0],str): print('   arg front',repr(z[0]),'body rep',S.rep.get(z[1]))
            elif isinstance(z,str): print('   str',z)
    pickle.dump(None,open('/dev/null','wb'))
    real=pickle.load(open('ufronts_7_9.pkl','rb'))[0]
    fr=set(a[0] for a in S.A)
    fake=[f for f in fr if f and f not in real]
    print('fake fronts',len(fake))
    def chain(a,d=0):
        if d>12: return
        y=S.why.get(a)
        print('  '*d, repr(a[0])[:60], 'REAL' if a[0] in real or a[0]=='' else 'fake', y[0] if y else None)
        if y and len(y)>2 and isinstance(y[2],tuple): chain(y[2],d+1)
        elif y and len(y)>1 and isinstance(y[-1],tuple): chain(y[-1],d+1)
    # shortest fake
    ff=min(fake,key=len) if fake else None
    for a in S.A:
        if a[0]==ff: chain(a); break
    print('--- real->fake transitions')
    seen=0
    for a in S.A:
        if not a[0] or a[0] in real: continue
        y=S.why.get(a)
        par=y[2] if y and len(y)>2 and isinstance(y[2],tuple) else (y[1] if y and len(y)>1 and isinstance(y[1],tuple) else None)
        if par is not None and (par[0] in real):
            print(y[0], y[1] if isinstance(y[1],str) else '', '| parent front', par[0], '| child front', a[0], '| parent body window', par[1][1] if par[1] else None)
            seen+=1
            if seen>12: break
