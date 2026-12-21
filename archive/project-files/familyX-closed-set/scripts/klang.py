# k-gram language over tokens D,o,i and widgets (110,011,001,000,010) and Z=single 0, with start ^ / end $ markers.
from collections import defaultdict
import itertools
MWIN=8
BITS={'D':'1100','o':'0110','i':'0010','6':'110','3':'011','1':'001','0':'000','2':'010','Z':'0'}
class KLang:
    def __init__(s,K,grams):
        s.K=K
        g=set(grams)
        for t in itertools.product('Doi',repeat=K): g.add(t)
        s.grams=g
        s.byctx=defaultdict(list)
        for gr in g:
            if gr[0]!='^': s.byctx[gr[1:]].append(gr[0])
        s.startok=set(gr[1:] for gr in g if gr[0]=='^')
        # end: contexts that may follow the last real symbol: grams ending with '$' padded
        s.start=(frozenset([(('$',)+('$',)*(K-2),None,0)]),'') if K>1 else None
        s.memo={}
        S0=set(s.start[0])
        while True:
            n=S0|set(s.step0(frozenset(S0),0))
            if n==S0: break
            S0=n
        s.memo={}
        s.start=(frozenset(S0),'')
    def step0(s,q,b):
        key=(q,b)
        if key in s.memo: return s.memo[key]
        out=set()
        for (ctx,t,j) in q:
            if t is None:
                for t2 in s.byctx.get(ctx,()):
                    if t2=='$': continue
                    bits=BITS[t2]
                    if bits[-1]==str(b):
                        if len(bits)==1: out.add(((t2,)+ctx[:-1],None,0))
                        else: out.add((ctx,t2,1))
            else:
                bits=BITS[t]
                if bits[-1-j]==str(b):
                    if j+1==len(bits): out.add(((t,)+ctx[:-1],None,0))
                    else: out.add((ctx,t,j+1))
        r=frozenset(out); s.memo[key]=r; return r
    def step(s,qq,b):
        q,win=qq
        sub=s.step0(q,b)
        # trailing zeros: the empty word read zeros -> stay (tokens ending in 0 are completed by padding)
        if qq==s.start and b==0: return qq
        if not sub: return None
        return (sub,(str(b)+win)[:MWIN])
    def pre(s,q,w):
        if q==s.start: w=w.rstrip('0')
        for c in reversed(w):
            if q is None: return None
            q=s.step(q,int(c))
        return q
    def boundary(s,q):
        return q is not None and any(x[1] is None and (getattr(s,'anystart',False) or x[0] in s.startok) for x in q[0])
    def member(s,w): return s.boundary(s.pre(s.start,w))

class FKLang(KLang):
    """L = Body | F . Body, Body = k-gram language (any symbol-aligned start), F = finite set of exact front words."""
    def __init__(s,K,grams,fronts):
        s.fronts=sorted(fronts)
        KLang.__init__(s,K,grams)
        s.anystart=True
        s.memo={}
    def step0(s,q,b):
        key=(q,b)
        if key in s.memo: return s.memo[key]
        body=frozenset(x for x in q if x[0]!='F')
        out=set(KLang.step0(s,body,b)) if body else set()
        if any(x[1] is None for x in body):
            for fi,f in enumerate(s.fronts):
                if f and f[-1]==str(b): out.add(('F',fi,len(f)-1))
        for x in q:
            if x[0]=='F':
                _,fi,pos=x
                if pos>0 and s.fronts[fi][pos-1]==str(b): out.add(('F',fi,pos-1))
        r=frozenset(out); s.memo[key]=r; return r
    def boundary(s,q):
        if q is None: return False
        for x in q[0]:
            if x[0]=='F':
                if x[2]==0: return True
            elif x[1] is None: return True
        return False
