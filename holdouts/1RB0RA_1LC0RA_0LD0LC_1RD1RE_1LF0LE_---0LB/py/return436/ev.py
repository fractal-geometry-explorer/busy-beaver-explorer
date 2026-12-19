import sys as _s
if hasattr(_s,'set_int_max_str_digits'): _s.set_int_max_str_digits(0)
import sys
from tm import ORIG
sys.setrecursionlimit(1000000)
NIL=('N',)
def W0(t): return ('W0',t)
def W1(t): return ('W1',t)
def X(n,t): return ('X',n,t)
def D(n,t): return ('D',n,t)
def putx(n,w):
    if n==0: return w
    if w[0]=='X': return ('X',n+w[1],w[2])
    return ('X',n-1,w)
def putd(n,w):
    if n==0: return w
    if w[0]=='D': return ('D',n+w[1],w[2])
    return ('D',n-1,w)
def push(c,w):
    if c==1: return ('W1',w)
    if w[0]=='W1':
        t=w[1]
        if t[0]=='W1' and t[1][0]=='W1': return putd(1,t[1][1])
        return putx(1,t)
    return ('W0',w)
def pop(w):
    k=w[0]
    if k=='N': return 0,w
    if k=='W0': return 0,w[1]
    if k=='W1': return 1,w[1]
    if k=='X': return 0,('W1',putx(w[1],w[2]))
    return 0,('W1',('W1',('W1',putd(w[1],w[2]))))
def wa(w): return W0(putx(1,w))
def wxa(v,w): return X(0,W0(X(v,w)))
def wma(w): return wxa(0,wa(w))
def move(q,c,l,r):
    t=ORIG[(q,c)]
    if t is None: return None
    w,d,q2=t
    if d=='R': return ('RH',q2,push(w,l),r)
    return ('LH',q2,l,push(w,r))
SW={'A':'B','B':'A'}
def micro(p):
    side,q,l,r=p
    if side=='LH':
        if l[0]=='N': return None
        if q=='F' and l[0]=='X': return ('LH','F',l[2],putx(l[1]+1,r))
        s,t=pop(l); return move(q,s,t,r)
    if q in 'AB' and r[0]=='X':
        n=r[1]
        return ('RH',SW[q] if n%2==0 else q, putx(n+1,l), r[2])
    s,t=pop(r); return move(q,s,l,t)
def execute(n,p):
    for _ in range(n):
        v=micro(p)
        if v is None: return p
        p=v
    return p
def start(w): return ('RH','A',X(1,W0(NIL)),w)
FUEL=[2000]
MAXUSED=[0]
def execute_count(n,p):
    for i in range(n):
        v=micro(p)
        if v is None: return p,i
        p=v
    return p,n
def single(w):
    p,used=execute_count(FUEL[0],start(w))
    if used>MAXUSED[0]: MAXUSED[0]=used
    if p[0]=='LH' and p[1]=='A' and p[2][0]=='N' and p[3][0]=='W1' and p[3][1][0]=='X':
        x=p[3][1]; return putx(x[1],x[2])
    return None
def terminal(w):
    p=execute(32000,start(w))
    if p[0]=='RH' and p[1]=='E':
        return p[3][0]!='W1'
    return False
SKIP=('skip',)
def blocks(cap,d,n): return min(cap,n//d)
def nsub(a,b): return a-b if a>b else 0
def drain(cap,c,d,early,j,k,r,f):
    m=blocks(cap,d,k+1)
    return ('direct',c*m,f(early*m, j+(2*d+c-early)*m, putd(nsub(k+1,d*m),r)))
def ev(n): return n%2==0
def after_middle(cap,v,f,j,t):
    while True:
        if t[0]=='W0' and t[1][0]=='X':
            k,r=t[1][1],t[1][2]
            if ev(j):
                f=(lambda f,j: (lambda s: f(putx(j,wa(s)))))(f,j); j,t=k,r; continue
            m=blocks(cap,4,j)
            return ('direct',2*m, wxa(v+2*m, wa(f(putx(nsub(j,4*m), wa(putd(2*m,putx(k,r))))))))
        if t[0]=='D':
            k,r=t[1],t[2]
            return drain(cap,2,6 if ev(j) else 2,2,j,k,r,lambda i,jj,s: wxa(v+i,wa(f(putx(jj,s)))))
        return SKIP
def carry(b,cap,v,j,t):
    m=blocks(cap,2,j if b else nsub(j,3))
    return ('nested',4*m,2*m,t,lambda r: wma(putx(v+2*m,wa(putx(nsub(j,2*m),wa(putd(2 if b else 0,putx(1+2*m,r))))))))
def after_a(cap,v,j,w):
    if w[0]=='D':
        return drain(cap,4,8,2,j,w[1],w[2],lambda i,jj,s: wma(putx(v+i,wa(putx(jj,s)))))
    if w[0]=='W0' and w[1][0]=='X':
        k,t=w[1][1],w[1][2]
        if ev(j):
            if k==0 and t[0]=='D' and t[1]==1 and t[2][0]=='X':
                return carry(True,cap,v,j,putx(t[2][1],t[2][2]))
            return SKIP
        if k==0: return SKIP
        return carry(False,cap,v,j,putx(k-1,t))
    return SKIP
def at_ma(cap,v,w):
    if w[0]=='W0' and w[1][0]=='X':
        j,t=w[1][1],w[1][2]
        if ev(v):
            if j==0 and t[0]=='D':
                k,r=t[1],t[2]
                m=blocks(cap,2,nsub(v,2))
                return ('direct',4*m,wma(putx(nsub(v,2*m),wa(putd(1,putx(6*m,putd(k,r)))))))
            return SKIP
        return after_a(cap,v,j,t)
    if w[0]=='D':
        return drain(cap,4,6 if ev(v) else 10,0,v,w[1],w[2],lambda _,jj,s: wma(putx(jj,s)))
    return SKIP
def at_xa(cap,v,w):
    if w[0]=='W0' and w[1][0]=='X':
        j,t=w[1][1],w[1][2]
        if v==0: return at_ma(cap//2,j,t)
        if ev(v):
            m=blocks(cap,2,v)
            return ('direct',2*m,wxa(nsub(v,2*m),wa(putd(2*m,putx(j,t)))))
        return after_middle(cap,v,lambda s:s,j,t)
    if w[0]=='D':
        return drain(cap,2,2 if ev(v) else 6,0,v,w[1],w[2],lambda _,jj,s: wxa(jj,s))
    return SKIP
def plan_for(n,w):
    if w[0]=='X':
        v,t=w[1],w[2]
        if v==0:
            if t[0]=='W0' and t[1][0]=='X': return at_xa(n//2,t[1][1],t[1][2])
            return SKIP
        k=v+1
        kk=2*(k//2)
        return ('nested',n,n,t if ev(k) else X(0,t),lambda r: putx(kk,r))
    if w[0]=='D':
        return drain(n//2,2,4,0,0,w[1],w[2],lambda _,jj,s: putx(jj,s))
    return SKIP
STATS={'single':0}
def S(j,n,w):
    while True:
        if j==0: return None
        if n==0: return w
        p=plan_for(n,w); j-=1
        if p[0]=='direct' and 0<p[1]<=n:
            n-=p[1]; w=p[2]; continue
        if p[0]=='nested' and 0<p[1]<=n:
            t=S(j,p[2],p[3])
            if t is None: return None
            n-=p[1]; w=p[4](t); continue
        STATS['single']+=1
        t=single(w)
        if t is None: return None
        n-=1; w=t
seed=wma(putd(3,X(0,W1(D(0,X(0,W1(X(0,D(0,W1(W1(NIL)))))))))))
def tolist(w):
    out=[]
    while w[0]!='N':
        if w[0]=='W0': out.append('0'); w=w[1]
        elif w[0]=='W1': out.append('1'); w=w[1]
        elif w[0]=='X': out.append('X%d'%(w[1]+1) if w[1]<10**6 else 'X(big)'); w=w[2]
        else: out.append('D%d'%(w[1]+1) if w[1]<10**6 else 'D(big)'); w=w[2]
    return ' '.join(out)
def denote(w):
    out=[]
    while w[0]!='N':
        if w[0]=='W0': out.append(0); w=w[1]
        elif w[0]=='W1': out.append(1); w=w[1]
        elif w[0]=='X': out+= [0,1]*(w[1]+1); w=w[2]
        else: out+=[0,1,1,1]*(w[1]+1); w=w[2]
    return out
