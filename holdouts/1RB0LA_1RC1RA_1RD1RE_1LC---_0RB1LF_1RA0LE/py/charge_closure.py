# Charge-skeleton closure for the token machine of 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE (README "The charge
# life cycle"). usage: python3 py/charge_closure.py X NRUN MAXLEN SEEDS   (run here: 8 2 10 2000)
# Abstract config: (typ, L, c, g, R)
#   L: tuple of items far->near; ('G',n) = n generic blocks (b = 2 mod 4), n in 1..N-1 or 'N+' ; ('B',v) explicit block.
#   R: tuple near->far; ('G',n) = n generic chains (k odd >=3, z = 2 mod 4); ('C',k,z) explicit chain; last item is
#      the end chain ('C',k,None).
#   values: int (exact, <= X) or ('b',r): any value > X with value % 4 == r.
import sys, itertools
from collections import deque, Counter
X=int(sys.argv[1]) if len(sys.argv)>1 else 8
NRUN=int(sys.argv[2]) if len(sys.argv)>2 else 2
MAXLEN=int(sys.argv[3]) if len(sys.argv)>3 else 12
REPS=64

def ab(v):
    if v is None: return None
    if v<=X: return v
    return ('b',v%4)
def conc(a):
    """representatives of an abstract value"""
    if a is None: return [None]
    if isinstance(a,int): return [a]
    r=a[1]; return [v for v in range(X+1,X+1+REPS) if v%4==r]
def amap(f,*args):
    out=set()
    for vs in itertools.product(*[conc(a) for a in args]):
        out.add(ab(f(*vs)))
    return out
def low(a): return a if isinstance(a,int) else X+1
def mod(a,m):
    if isinstance(a,int): return a%m
    assert m in (2,4); return a[1]%m

def gen_block(a): return a is not None and mod(a,4)==2
def gen_chain(k,z): return z is not None and mod(k,2)==1 and low(k)>=3 and mod(z,4)==2
GBLOCK=sorted({ab(v) for v in range(2,X+REPS,4)},key=str)
GBODY=sorted({ab(v) for v in range(3,X+REPS,2)},key=str)
GGAP=sorted({ab(v) for v in range(2,X+REPS,4)},key=str)

def runinc(n): return n+1 if n!='+' and n+1<NRUN else '+'
def runpops(n):
    if n=='+': return [NRUN-1 if NRUN>1 else '+','+']  # remaining count
    return [n-1]

# --- L operations (top = last) ---
def L_push(L,b):
    if b==0: raise Exception('push 0 block')
    if gen_block(b):
        if L and L[-1][0]=='G': return L[:-1]+(('G',runinc(L[-1][1])),)
        return L+(('G',1),)
    return L+(('B',b),)
def L_pop(L):
    """yields (value, L')"""
    if not L: yield 0,L; return
    it=L[-1]
    if it[0]=='B': yield it[1],L[:-1]; return
    for rem in set(runpops(it[1])):
        L2=L[:-1]+((('G',rem),) if rem!=0 else ())
        for v in GBLOCK: yield v,L2

# --- R operations (top = first) ---
def R_pushc(R,k,z):
    if gen_chain(k,z):
        if R and R[0][0]=='G': return (('G',runinc(R[0][1])),)+R[1:]
        return (('G',1),)+R
    return (('C',k,z),)+R
def R_pop(R):
    it=R[0]
    if it[0]=='C': yield it[1],it[2],R[1:]; return
    for rem in set(runpops(it[1])):
        R2=((('G',rem),) if rem!=0 else ())+R[1:]
        for k in GBODY:
            for z in GGAP: yield k,z,R2

class BadE(Exception): pass

def push_chain(R,k,g):
    """push body k and head gap g (abstract); yields R'"""
    if g is None:
        if R: raise BadE('end push with R')
        yield (('C',k,None),); return
    for z in amap(lambda x:x-1,g):
        if z==1:
            for k2,z2,R2 in R_pop(R):
                for K in amap(lambda a,b:a+b,k,k2):
                    if z2 is None: yield (('C',K,None),)+R2
                    else: yield R_pushc(R2,K,z2)
        elif isinstance(z,int) and z%2: raise BadE('odd gap pushed %s'%z)
        elif not isinstance(z,int) and z[1]%2: raise BadE('odd gap pushed')
        else: yield R_pushc(R,k,z)

def succ(cfg):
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
                for b in amap(lambda x:x+1,c): out.append(('D',L_push(L,b),nc,None,()))
            continue
        if isinstance(z,int) and z%2: raise BadE('S at odd gap %s'%z)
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
                                    R3=(('C',nk,None),)+rest2 if z2 is None else R_pushc(rest2,nk,z2)
                                    out.append(('D',L2,nc,ng,R3))
                continue
            if low(k2)>=2 or not isinstance(k2,int):
                for nk in amap(lambda x:x-1,k2):
                    for ng in amap(lambda x:2*x-3,k):
                        for nc in amap(lambda x:x+4,c):
                            R3=(('C',nk,None),)+rest2 if z2 is None else R_pushc(rest2,nk,z2)
                            out.append(('D',L,nc,ng,R3))
                continue
            # k2 == 1
            if z2 is None:
                for nc in amap(lambda x:x+4,c): out.append(('D',L,nc,None,()))
                continue
            raise BadE('SdefL finite: defect k=%s then lone 1 then gap %s'%(k,z2))
    return out

def abstract_real(cfg):
    typ,L,c,g,R=cfg
    L2=()
    for b in L: L2=L_push(L2,ab(b))
    R2=()
    for (k,z) in reversed(R):
        if z is None: R2=(('C',ab(k),None),)
        else: R2=R_pushc(R2,ab(k),ab(z))
    return (typ,L2,ab(c),ab(g),R2)

def show(cfg):
    typ,L,c,g,R=cfg
    f=lambda a:'?' if a is None else (str(a) if isinstance(a,int) else 'b%d'%a[1])
    s=' '.join(('g%s'%it[1]) if it[0]=='G' else 'B'+f(it[1]) for it in L)
    s+=' |%s c%s %s| '%(typ,f(c),'' if typ=='S' else 'g'+f(g))
    s+=' '.join(('g%s'%it[1]) if it[0]=='G' else '%s.%s'%(f(it[1]),'$' if it[2] is None else f(it[2])) for it in R)
    return s

if __name__=='__main__':
    import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import token_machine as macro
    from charge_life import sym_step as sstep
    cells=[0]*200; h=100
    cells,h,kind,k0=macro.run_to_next(cells,h,0)
    cfg=macro.from_tape(cells,h,kind)
    seeds=set()
    steps=k0
    for i in range(int(sys.argv[4]) if len(sys.argv)>4 else 2000):
        seeds.add(abstract_real(cfg)); cfg,_=sstep(cfg)
    parent={s:None for s in seeds}
    dq=deque(seeds); seen=set(seeds); n=0; toolong=0
    while dq:
        cfg=dq.popleft(); n+=1
        try: nx=succ(cfg)
        except BadE as e:
            print('FAIL',e); 
            tr=[]; x=cfg
            while x is not None: tr.append(x); x=parent[x]
            for x in reversed(tr[:40]): print('  ',show(x))
            print('trace len',len(tr)); sys.exit(1)
        for y in nx:
            if len(y[1])+len(y[4])>MAXLEN: toolong+=1; continue
            if y not in seen:
                seen.add(y); parent[y]=cfg; dq.append(y)
        if n%200000==0: print('...',n,len(seen),toolong,flush=True)
    print('CLOSED' if not toolong else 'closed up to length cap (%d cut)'%toolong, len(seen))
