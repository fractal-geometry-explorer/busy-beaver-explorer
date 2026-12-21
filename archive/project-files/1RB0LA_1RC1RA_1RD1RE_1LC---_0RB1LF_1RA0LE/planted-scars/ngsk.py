# n-gram closure over charge skeletons (item 19). Sides are near->far tuples of items:
#  L items: ('G',n) n in {1,'+'} generic blocks (b = 2 mod 4); ('B',v) explicit block; ('E',) blank end
#  R items: ('G',n) generic chains (k odd >= 3, z = 2 mod 4); ('C',k,z) explicit chain (z None = end chain); ('E',)
# Abstract config: (typ, Lw, c, g, Rw), windows of exactly W items or shorter ending with ('E',).
# NG[side]: set of (W+1)-substrings (or shorter END-terminated suffixes) of each side.
import sys, itertools, time
from collections import deque
X=int(sys.argv[1]); W=int(sys.argv[2]); SEEDS=int(float(sys.argv[3])); REPS=48
END=('E',)
def ab(v):
    if v is None: return None
    if v<=X: return v
    return ('b',v%4)
def conc(a):
    if a is None: return [None]
    if isinstance(a,int): return [a]
    return [v for v in range(X+1,X+1+REPS) if v%4==a[1]]
def amap(f,*args):
    return {ab(f(*vs)) for vs in itertools.product(*[conc(a) for a in args])}
def low(a): return a if isinstance(a,int) else X+1
def mod(a,m): return a%m if isinstance(a,int) else a[1]%m
def gen_block(a): return a is not None and mod(a,4)==2
def gen_chain(k,z): return z is not None and mod(k,2)==1 and low(k)>=3 and mod(z,4)==2
GBLOCK=sorted({ab(v) for v in range(2,X+REPS,4)},key=str)
GBODY=sorted({ab(v) for v in range(3,X+REPS,2)},key=str)
GGAP=sorted({ab(v) for v in range(2,X+REPS,4)},key=str)
def inc(n): return '+' if n!='+' else '+'
class Bad(Exception): pass

# side ops on full (expanded) near->far tuples
def L_push(T,b):
    if b==0 or mod(b,2)==1: raise Bad('push block %s'%(b,))
    if gen_block(b):
        if T and T[0][0]=='G': return (('G','+'),)+T[1:]
        return (('G',1),)+T
    return (('B',b),)+T
def L_pop(T):
    it=T[0]
    if it==END: yield 0,T; return
    if it[0]=='B': yield it[1],T[1:]; return
    rems=[0] if it[1]==1 else [1,'+']
    for rem in rems:
        T2=((('G',rem),) if rem!=0 else ())+T[1:]
        for v in GBLOCK: yield v,T2
def R_pushc(T,k,z):
    if z is None: raise Bad('end chain push')
    if gen_chain(k,z):
        if T and T[0][0]=='G': return (('G','+'),)+T[1:]
        return (('G',1),)+T
    return (('C',k,z),)+T
def R_pushany(T,k,z):
    if z is None:
        if T!=(END,): raise Bad('end chain not last')
        return (('C',k,None),)+T
    return R_pushc(T,k,z)
def R_pop(T):
    it=T[0]
    if it==END: raise Bad('pop past right end')
    if it[0]=='C': yield it[1],it[2],T[1:]; return
    rems=[0] if it[1]==1 else [1,'+']
    for rem in rems:
        T2=((('G',rem),) if rem!=0 else ())+T[1:]
        for k in GBODY:
            for z in GGAP: yield k,z,T2

def push_chain(R,k,g):
    if g is None:
        if R!=(END,): raise Bad('end push with R')
        yield (('C',k,None),END); return
    for z in amap(lambda x:x-1,g):
        if z==1:
            for k2,z2,R2 in R_pop(R):
                for K in amap(lambda a,b:a+b,k,k2): yield R_pushany(R2,K,z2)
        elif mod(z,2)==1: raise Bad('odd gap pushed %s'%(z,))
        else: yield R_pushc(R,k,z)

def succ(cfg):
    """cfg with expanded side tuples -> list of successors (expanded tuples)."""
    typ,L,c,g,R=cfg
    out=[]
    if typ=='D':
        if mod(c,2)==1:
            for k in amap(lambda x:(x+1)//2,c):
                for R2 in push_chain(R,k,g): out.append(('S',L,1,0,R2))
            return out
        for b2,L1 in L_pop(L):
            for b3,L2 in L_pop(L1):
                for k in amap(lambda x:x//2,c):
                    for R2 in push_chain(R,k,g):
                        for nc in amap(lambda x:x+3,b3):
                            for ng in amap(lambda x:x+1,b2):
                                out.append(('D',L2,nc,ng,R2))
        return out
    for k,z,rest in R_pop(R):
        if z is None:
            for nc in amap(lambda x:2*x,k):
                for b in amap(lambda x:x+1,c): out.append(('D',L_push(L,b),nc,None,(END,)))
            continue
        if mod(z,2)==1: raise Bad('S at odd gap %s'%(z,))
        if z==2:
            for nc in amap(lambda x:2*x-1,k):
                for b in amap(lambda x:x+1,c): out.append(('S',L_push(L,b),nc,0,rest))
            continue
        if z!=0:
            for nc in amap(lambda x:2*x,k):
                for b in amap(lambda x:x+1,c):
                    for ng in amap(lambda x:x-3,z): out.append(('D',L_push(L,b),nc,ng,rest))
            continue
        for k2,z2,rest2 in R_pop(rest):
            if k==1:
                for b2,L1 in L_pop(L):
                    for b3,L2 in L_pop(L1):
                        for nk in amap(lambda a,b:a+(b-1)//2,k2,c):
                            for nc in amap(lambda x:x+3,b3):
                                for ng in amap(lambda x:x+1,b2):
                                    out.append(('D',L2,nc,ng,R_pushany(rest2,nk,z2)))
                continue
            if low(k2)>=2:
                for nk in amap(lambda x:x-1,k2):
                    for ng in amap(lambda x:2*x-3,k):
                        for nc in amap(lambda x:x+4,c):
                            out.append(('D',L,nc,ng,R_pushany(rest2,nk,z2)))
                continue
            if z2 is None:
                for nc in amap(lambda x:x+4,c): out.append(('D',L,nc,None,(END,)))
                continue
            raise Bad('DANGER: defect k=%s then lone 1 then gap %s'%(k,z2))
    return out

NG={'L':set(),'R':set()}
def grams(T):
    """all (W+1)-substrings of T (T ends with END or is long); END-terminated shorter tails included"""
    out=[]
    n=len(T)
    for i in range(n):
        s=T[i:i+W+1]
        if len(s)==W+1 or (s and s[-1]==END): out.append(s)
        if len(s)<W+1: break
    return out
def window(T): return T[:W]
def expand(T,side,need):
    """extend window T (len W or END-terminated) to length >= need (or END)."""
    res=[T]
    while True:
        done=[]; todo=[]
        for t in res:
            (done if (t[-1]==END or len(t)>=need) else todo).append(t)
        if not todo: return done
        nxt=[]
        for t in todo:
            key=t[-W:]
            for y in EXT[side].get(key,()):
                nxt.append(t+(y,))
        res=done+nxt
EXT={'L':{},'R':{}}
def add_gram(side,s):
    if s in NG[side]: return False
    NG[side].add(s)
    if len(s)==W+1: EXT[side].setdefault(s[:W],set()).add(s[W])
    return True

def abstract_real(cfg):
    typ,L,c,g,R=cfg
    Lt=(END,)
    for b in L: Lt=L_push(Lt,ab(b))
    Rt=(END,)
    for (k,z) in reversed(R): Rt=R_pushany(Rt,ab(k),ab(z))
    return (typ,Lt,ab(c),ab(g),Rt)

def show(cfg):
    typ,L,c,g,R=cfg
    f=lambda a:'?' if a is None else (str(a) if isinstance(a,int) else 'b%d'%a[1])
    def it(x):
        if x==END: return '$'
        if x[0]=='G': return 'G%s'%x[1]
        if x[0]=='B': return 'B'+f(x[1])
        return '%s.%s'%(f(x[1]),'$' if x[2] is None else f(x[2]))
    return ' '.join(it(x) for x in reversed(L))+' |%s c%s g%s| '%(typ,f(c),f(g))+' '.join(it(x) for x in R)

if __name__=='__main__':
    import token_machine as macro
    from charge_life import sym_step
    cells=[0]*200; h=100
    cells,h,kind,k0=macro.run_to_next(cells,h,0)
    cfg=macro.from_tape(cells,h,kind)
    seeds=set()
    for i in range(SEEDS):
        a=abstract_real(cfg)
        for s in grams(a[1]): add_gram('L',s)
        for s in grams(a[4]): add_gram('R',s)
        seeds.add((a[0],window(a[1]),a[2],a[3],window(a[4])))
        cfg,_=sym_step(cfg)
    print('seeds',len(seeds),'grams',len(NG['L']),len(NG['R']),flush=True)
    parent={s:None for s in seeds}
    seen=set(seeds)
    t0=time.time(); rnd=0
    while True:
        rnd+=1; changed=False; nexp=0
        for x in list(seen):
            typ,Lw,c,g,Rw=x
            for Le in expand(Lw,'L',W+2):
                for Re in expand(Rw,'R',W+2):
                    try: ys=succ((typ,Le,c,g,Re))
                    except Bad as e:
                        print('FAIL',e,'round',rnd); print('  at',show((typ,Le,c,g,Re)))
                        tr=[];z=x
                        while z is not None and len(tr)<60: tr.append(z); z=parent[z]
                        for z in reversed(tr): print('   ',show(z))
                        sys.exit(1)
                    nexp+=1
                    for y in ys:
                        for s in grams(y[1]): changed|=add_gram('L',s)
                        for s in grams(y[4]): changed|=add_gram('R',s)
                        yw=(y[0],window(y[1]),y[2],y[3],window(y[4]))
                        if yw not in seen: seen.add(yw); parent[yw]=x; changed=True
        print('round',rnd,'configs',len(seen),'grams',len(NG['L']),len(NG['R']),'exp',nexp,'%.0fs'%(time.time()-t0),flush=True)
        if not changed: print('CLOSED'); break
