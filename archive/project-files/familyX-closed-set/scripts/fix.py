# Relational fixpoint over a reverse-reading DFA (subset construction of a token k-gram NFA).
import sys, pickle
from collections import defaultdict
MWIN=8
TOKBITS={'D':'1100','o':'0110','i':'0010','a':'0001','c':'0011','0':'0','1':'1'}
class Lang:
    def __init__(s,K,grams):
        s.K=K; s.grams=grams
        s.byctx=defaultdict(list)   # context (next K-1 tokens, shallow->deep order) -> tokens t allowed in front
        for g in grams: s.byctx[g[1:]].append(g[0])
        s.start=(frozenset([(('E',)*(K-1),None,0)]),'')
        s.memo={}
    def step(s,qq,b):
        q,win=qq
        sub=s.step0(q,b)
        if not sub: return None
        return (sub,(str(b)+win)[:MWIN])
    def step0(s,q,b):
        key=(q,b)
        if key in s.memo: return s.memo[key]
        out=set()
        for (ctx,t,j) in q:
            if t is None:
                for t2 in s.byctx.get(ctx,()):
                    bits=TOKBITS[t2] if t2 in TOKBITS else t2[1:]
                    if bits[-1]==str(b):
                        if len(bits)==1: out.add(((t2,)+ctx[:-1],None,0))
                        else: out.add((ctx,t2,1))
            else:
                bits=TOKBITS[t] if t in TOKBITS else t[1:]
                if bits[-1-j]==str(b):
                    if j+1==len(bits): out.add(((t,)+ctx[:-1],None,0))
                    else: out.add((ctx,t,j+1))
        r=frozenset(out); s.memo[key]=r; return r
    def pre(s,q,w):
        if q==s.start: w=w.rstrip('0')
        for c in reversed(w):
            if q is None: return None
            q=s.step(q,int(c))
        return q
    def boundary(s,q):  # some parse ends at a token boundary
        return q is not None and any(x[1] is None for x in q[0])
RULES=[('01','R1'),('000','R2'),('0010','R3'),('00110','R5'),('0011100','R6'),('1100','R4'),('1101100','R7')]
BAD=['10','111','11010','110111','1101101','001111','0011101']
def run(L, s4, maxstates=200000, inits=None):
    # all DFA states reachable from start (reverse reading), restricted to boundary at the end
    states={L.start}; todo=[L.start]; rep={L.start:''}
    from collections import deque
    todo=deque([L.start])
    while todo:
        q=todo.popleft()
        for b in (0,1):
            r=L.step(q,b)
            if r and r not in states:
                states.add(r); todo.append(r); rep[r]=str(b)+rep[q]
                if len(states)>maxstates: raise Exception('too many states')
    # state of a word = boundary-restricted subset; a word is in L iff nonempty boundary subset
    # preimage tables
    pre_cache={}
    def preimg(q,w):
        if w not in pre_cache:
            d=defaultdict(list)
            for r in states: d[L.pre(r,w)].append(r)
            pre_cache[w]=d
        return pre_cache[w].get(q,[])
    def B(q): return q
    rho=defaultdict(set); A=set(); work=[]; deps=defaultdict(set)
    why={}
    def addA(q,y=None):
        if q not in A: A.add(q); work.append(q); why.setdefault(q,y)
    def use(r,q,y=None):
        addA(r,y); deps[r].add(q); return rho[r]
    L.why=why; L.rep=rep; wit={}
    L.wit=wit
    def W(q):
        r=wit.get(q, rep.get(q))
        return r if r is not None else '?'
    if inits is None:
        top0=B(L.pre(L.start,s4)); addA(top0); tops={top0}
    else:
        tops=set()
        for w0 in inits:
            for r in states:
                if L.pre(r,'')==r and getattr(L,'initpred')(r,w0): addA(r,('init',w0))
    it=0
    while work:
        q=work.pop(); it+=1
        if not L.boundary(q):
            if getattr(L,'ignore_empty',False): continue
            L.A=A; L.rho=rho
            return ('EMPTY', why.get(q), W(q))
        new=set()
        for w in BAD:
            if preimg(q,w): L.A=A; L.rho=rho; return ('BAD',w,q,W(q),[rep[r] for r in preimg(q,w)][:3])
        for w,name in RULES:
            for r in preimg(q,w):
                if name not in ('R1','R2') and not L.boundary(r) and not getattr(L,'ignore_empty',False): return ('EMPTY', ('suffix of',q), rep[r])
                if name=='R1': z=B(L.pre(r,'00')); new.add(z); why.setdefault(z,('R1 res',r,q)); wit.setdefault(z,'00'+W(r))
                elif name=='R2': z=B(L.pre(r,'011')); new.add(z); why.setdefault(z,('R2 res',r,q)); wit.setdefault(z,'011'+W(r))
                else:
                    ts=list(use(r,q,('arg of',name,q)))
                    for t in ts:
                        if name=='R3': z=B(L.pre(t,'0110')); new.add(z); why.setdefault(z,('R3 res',t,q)); wit.setdefault(z,'0110'+W(t))
                        elif name=='R5': z=B(L.pre(t,'01100')); new.add(z); why.setdefault(z,('R5 res',t,q)); wit.setdefault(z,'01100'+W(t))
                        elif name=='R6': z=B(L.pre(t,'0110110')); new.add(z); why.setdefault(z,('R6 res',t,q)); wit.setdefault(z,'0110110'+W(t))
                        elif name=='R4':
                            for u in list(use(t,q,('2nd arg R4',q))): z=B(L.pre(u,'1100')); new.add(z); why.setdefault(z,('R4 res',u,t,q)); wit.setdefault(z,'1100'+W(u))
                        elif name=='R7':
                            a=B(L.pre(t,'110')); why.setdefault(a,('R7 110+res',t,q)); wit.setdefault(a,'110'+W(t))
                            for u in list(use(a,q)): new.add(B(L.pre(u,'1100')))
        if not new<=rho[q]:
            rho[q]|=new
            for p in deps[q]: work.append(p)
        if q in tops:
            for t in list(rho[q]):
                n=B(L.pre(t,'0'))
                wit.setdefault(n,'0'+W(t))
                if n not in tops: tops.add(n); addA(n,('top',t,q))
    L.A=A; L.rho=rho
    return ('CLOSED',len(A),len(states),it)
if __name__=='__main__':
    K,grams,words=pickle.load(open(sys.argv[1],'rb'))
    L=Lang(K,grams)
    res=run(L,'0011100')
    print(res[0], res[1:] if res[0]=='CLOSED' else '')
    def show(q,d=0):
        if d>6: return
        y=L.why.get(q); print('  '*d, 'state rep:', L.rep.get(q,'?')[:60], 'why:', y[0] if y else None)
        if y:
            for z in y[1:]:
                if isinstance(z,frozenset): show(z,d+1)
    if res[0]=='EMPTY': print(res[1][0] if res[1] else None); [show(z) for z in (res[1] or [])[1:] if isinstance(z,frozenset)]
    sys.exit()
    if res[0]!='CLOSED':
        q=res[-1]; print('state size',len(q)); print(sorted(q)[:10])
