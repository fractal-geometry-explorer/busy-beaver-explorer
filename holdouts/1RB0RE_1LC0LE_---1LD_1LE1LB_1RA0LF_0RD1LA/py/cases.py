"""The next visit of the left end with case splits, as a prototype of lean/Cases.lean (`stp`, `split`, `tree`).

A number or a length is a sum over the variables j i c y k a b d (tuples of coefficients).  `step` makes one move or raises Split
with the question that it needs answered; `tree` answers it in every way, `follow` for given values of the variables.
`absn` writes the junk of a run with variables, `fr` is a front list.  Lean proves the moves; this file only finds the rows."""
import math
class Stuck(Exception):pass
def isn(x):return isinstance(x,int)
def isnum(x): return isn(x) or x[0] in 'BL'
def isW(x): return not isn(x) and x[0]=='W'
def isF(x): return not isn(x) and x[0]=='F'
def addn(a,k): return a+k if isn(a) else a[:-1]+(a[-1]+k,)
V='jicykabd'
def var(x): return tuple(int(a==x) for a in V)
J,I,C_,Y,K_=map(var,V[:5]); Z=(0,)*len(V)
def plus(s,t,m=1): return tuple(a+m*b for a,b in zip(s,t))
K=('W',K_)
class Split(Exception):pass          # (kind, var, ...)
def grow(a,t,k):  # number + 5*t + k
    if isn(a): a=('L',0,Z,a)
    if a[0]!='L': raise Stuck('grow')
    return ('L',a[1],plus(a[2],t),a[3]+k)
def W(t): return [('W',t)] if t!=Z else []
def fz(t): return [('F',t)] if t!=Z else [5,5]
def dbl(t): return tuple(2*a for a in t)
def norm(l):
    out=[]
    for a in reversed(l):
        if isW(a) or isF(a):
            v=6 if isW(a) else 5
            i=len(out)
            while i>0 and out[i-1]==v:i-=1
            out.insert(i,a)
        else: out.append(a)
    return out[::-1]
def bump(l,k,opn):
    if not l:
        if opn: raise Stuck('bump X')
        return [k]
    if isnum(l[0]): return [addn(l[0],k)]+l[1:]
    if l[0][0] in 'WF': raise Split('low',[x for x in range(len(V)) if l[0][1][x]][0])
    raise Stuck('bump token')
def moves(a): return a!=0 if isn(a) else a[0]!='L' or a[-1]>=1
def light(p): return not p or (p[0]==6 and all(x in(4,6) or isW(x) for x in p))
def sw(l,p):
    """The words in front of l, put onto p."""
    m=0
    while m<len(l) and (l[m]==6 or isW(l[m])): m+=1
    return l[m:],l[:m][::-1]+p
def fives(l):
    i=0
    while i<len(l) and l[i]==5:i+=1
    return i,l[i:]
def dec(a):
    """One less, for a number of at least two."""
    return addn(a,-1) if isnum(a) and (a if isn(a) else a[-1])>=(1 if not isn(a) and a[0]=='B' else 2) else None
def loopL(t,p):
    """Rounds in front of words and separators, 0 0 and a number: each takes a word from the last block."""
    m=0
    while m<len(p) and (p[m] in(4,6) or isW(p[m])): m+=1
    if 4 not in p[:m] or p[m:m+2]!=[0,0] or len(p)<m+3 or not(isn(p[m+2]) or p[m+2][0]=='L'): return
    k=m
    while p[k-1]!=4: k-=1
    b=p[k:m]; n=b.count(6); T=Z
    for x in b:
        if isW(x): T=plus(T,x[1])
    u=tuple(map(min,t,T)); one=int(u==t and n>0)
    if u==Z and not one:
        if T==Z: return
        a=[x for x in range(len(V)) if t[x]]; c=[x for x in range(len(V)) if T[x]]
        if a: raise Split('cmp',a[0],c[0])
        raise Split('low',c[0])
    return (None if one else plus(t,u,-1)),[6]*(2*one)+W(dbl(u))+p[:k]+[6]*(n-one)+W(plus(T,u,-1))+[0,0,grow(p[m+2],u,5*one)]+p[m+3:]
def loopA(l,p,X,e):
    if l[:2]!=[1,6]: return
    i,s=fives(l[2:])
    if not s or not isF(s[0]): return
    b=s[0][1]; l=[1,6]+[5]*i+s[1:]
    if p[:1]==[6]:
        r,x=sw(p,[])
        if len(r)>2 and r[:2]==[0,0] and (isn(r[2]) or r[2][0]=='L'):
            return 'A',l,W(b)+[6]+p[:len(x)]+[0,0,grow(r[2],b,5)]+r[3:],X
    if p[:1]==[6]:
        o=loopL(b,p)
        if o: return 'A',l[:2+i]+(fz(o[0]) if o[0] else [])+l[2+i:],o[1],X
    if e and light(p): return 'A',l,W(dbl(b))+[6,6]+p,(X[0]+1,plus(X[1],b))
def longA(l,p,X):
    if l[:1]!=[1] or not p or p[0]==0: return
    m=0
    while m<len(p) and moves(p[m]): m+=1
    if m==0: raise Stuck('A token')
    return 'A',[1]+p[:m][::-1]+l[1:],p[m:],X
def longC(l,p,X,e):
    if l[:1]==[5] and p[:1]==[4]:
        r,x=sw(l[1:],p[1:])
        if r and dec(r[0]): return 'C',[dec(r[0])]+r[1:],[4,6]+x,X
    if l[:1]==[6]:
        r,x=sw(l[1:],[]); i,s=fives(r)
        if s and isF(s[0]) and p:
            if isn(p[0]) or p[0][0]=='L':
                b=s[0][1]; return 'C',[6,6]+norm(W(b)+x)+[5]*i+s[1:],[grow(p[0],b,5)]+p[1:],X
        elif i>1:
            k=i//2
            if not p and not e or p and isnum(p[0]): return 'C',[6]*(k+1)+x+[5]*(i%2)+s,bump(p,5*k,e),X
        elif r and dec(r[0]) and (not p and not e or p and isnum(p[0])):
            return 'C',[dec(r[0])]+r[1:],[4]+x+[0,0]+bump(p,1,e),X
def step(q,l,p,X,o=False,e=True):
    """o: left goes on, e: right goes on (X)"""
    l=norm(l);p=norm(p)
    s=(loopA(l,p,X,e) or longA(l,p,X)) if q=='A' else longC(l,p,X,e) if q=='C' else None
    if s: return s
    if q=='A':
        if not p:
            if not e: return 'C',bump(l,1,o),[1],X
            if len(l)<2 or l[0]!=1: raise Stuck('X')
            t=l[1]
            if isn(t) and t>=2 or not isn(t) and (t[0]=='B' and t[-1]>=1 or t[0]=='L' and t[-1]>=2): return 'C',[addn(t,-1)]+l[2:],[4],(X[0]+1,X[1])
            raise Stuck('X top')
        a=p[0]
        if isn(a) and a>0: return 'A',[1]+bump(l,a-1,o),p[1:],X
        if isn(a):
            if len(p)<2:
                if e: raise Stuck('0X')
                return 'C',bump(l,1,o),[1],X
            b=p[1]
            if b==0: return 'C',bump(l,1,o),bump(p[2:],1,e),X
            if isnum(b):
                if not isn(b) and b[-1]<1: raise Stuck('0 num')
                return 'E',bump(l,1,o),[0,addn(b,-1)]+p[2:],X
            raise Stuck('0 token')
        if l and l[0]==1:
            if not isn(a) and a[0]=='L' and a[-1]<1: raise Stuck('A num')
            return 'A',[1,a]+l[1:],p[1:],X
        raise Stuck('A token')
    m=l[0] if l else 0
    if not l and o: raise Stuck('left')
    r=l[1:]
    if q=='C':
        if isn(m):
            if m==0:return None
            if m==1:return 'E',r,bump(p,2,e),X
            if m==2:return 'C',r,bump(p,3,e),X
            if m==3:return 'E',bump(r,2,o),[0]+bump(p,1,e),X
            if m==4:return 'A',bump(r,1,o),[1]+bump(p,2,e),X
            if m==5:
                if r and isW(r[0]) and p and p[0]==4: return 'C',[5]+r[1:],[4,r[0]]+p[1:],X
                return 'E',bump(r,1,o),[0,0,0]+bump(p,2,e),X
            if m==6:
                if len(r)>1 and isW(r[0]) and isn(r[1]) and r[1]>=2: return 'C',[r[1]-1]+r[2:],[4,r[0],0,0]+bump(p,1,e),X
                return 'E',bump(r,1,o),[0]*5+bump(p,1,e),X
            return 'C',[m-6]+r,[4]+bump(p,1,e),X
        if m[0]=='B' and m[2]>=1: return 'C',[m[2]]+r,[4,('F',m[1])]+bump(p,1,e),X
        if m[0]=='L':
            u,t,c=m[1:]
            if u%12 or any(a%12 for a in t):
                if u==1 and t!=Z: raise Split('fresh')
                if u%12: raise Split('mod',3,12)
                x=[x for x in range(len(V)) if t[x]%12][0]
                raise Split('mod',x,12//math.gcd(12,t[x]))
            if c<19: raise Split('low',([x for x in range(len(V)) if t[x]]+[3])[0])
            r1=(c-1)%6+1; n=(c-r1)//6; T=tuple(5*a//12 for a in t); T=plus(T,Y,u//12)
            return 'C',[r1]+r,[4]+[5]*(n-3)+fz(T)+bump(p,1,e),X
        if m[0] in 'WF': raise Split('low',[x for x in range(len(V)) if m[1][x]][0])
        raise Stuck('C token')
    if isn(m):
        if m==0:return 'A',bump(r,1,o),p,X
        if m==1:return 'A',bump(r,1,o),bump(p,1,e),X
        if m==2:return 'E',bump(r,1,o),[0,0]+p,X
        return 'A',[m-2]+r,[1]+p,X
    if m[0] in 'BL' and m[-1]>=3: return 'A',[addn(m,-2)]+r,[1]+p,X
    raise Stuck('E token')
HOME=[0,0,0,6,4,5]
def sub(l,x,t,c):
    """The variable x becomes t + c."""
    def lin(s): return plus(s[:x]+(0,)+s[x+1:],t,s[x]),s[x]*c
    o=[]
    for a in l:
        if isn(a): o.append(a); continue
        if a[0]=='W': s,d=lin(a[1]); o+=[6]*d+W(s)
        elif a[0]=='F': s,d=lin(a[1]); o+=[5]*(2*d)+fz(s)
        elif a[0]=='B': s,d=lin(a[1]); o.append(('B',s,a[2]+12*d))
        else:
            u,s,k=a[1:]; s,d=lin(s); k+=5*d
            if x==3:
                assert plus(t,Y,-t[3])==Z; k+=u*c; u=u*t[3]
            else: assert t[3]==0 or 1
            o.append(('L',u,s,k))
    return norm(o)
def subX(X,x,t,c): s=X[1]; return X[0]+s[x]*c,plus(s[:x]+(0,)+s[x+1:],t,s[x])
def hasy(a): return not isn(a) and (a[1][3]>0 if a[0] in 'WFB' else a[1]>0 or a[2][3]>0)
def branches(sp):
    """[(var, t, c)] lists of substitutions, one after the other."""
    k=sp[0]
    if k=='low': x=sp[1]; return [[(x,Z,0)],[(x,var(V[x]),1)]]
    if k=='mod': x,m=sp[1:]; return [[(x,tuple(m*a for a in var(V[x])),s)] for s in range(m)]
    if k=='cmp': x,y=sp[1:]; a,b=var(V[x]),var(V[y]); return [[(y,plus(a,b),0)],[(x,plus(a,b),1)]]
def tree(q,l,p,X,e,depth,cnt,maxn=6000):
    """-> leaves [(p,X)] or raises Stuck."""
    for i in range(maxn):
        cnt[0]+=1
        if cnt[0]>cnt[1]: raise Stuck('budget %s %s | %s'%(q,l,p))
        try: s=step(q,l,p,X,False,e)
        except Split as sp:
            sp=sp.args
            if sp[0]=='fresh':
                a=l[0]
                if a[1]!=1 or sum(map(hasy,l+p))!=1 or a[2][3] or X[1][3]: raise Stuck('fresh')
                l=[('L',1,Z,a[3])]+l[1:]; cnt[3].append('fresh'); continue
            if depth==0: raise Stuck('depth %s %s %s | %s'%(sp,q,l,p))
            cnt[3].append(sp); out=[]
            for b in branches(sp):
                l2,p2,X2=l,p,X
                for z in b: l2,p2,X2=sub(l2,*z),sub(p2,*z),subX(X2,*z)
                out+=tree(q,l2,p2,X2,e,depth-1,cnt)
            cnt[2]+=1
            return out
        if s is None: raise Stuck('HALT')
        q,l,p,X=s
        if q=='E' and l==[1] and p[:6]==HOME: return [(norm(p[6:]),X)]
    raise Stuck('long')
def grow_tree(X0,e,depth=60,budget=60000):
    cnt=[0,budget,0,[]]
    try: o=tree('E',[1],HOME+X0,(0,Z),e,depth,cnt)
    except Stuck as x: return 'STUCK %s'%x,cnt
    return o,cnt
FR=[('rebuild',[])]+[(f'{sp}{i}',sp+[6]*i) for sp in([4],[4,4]) for i in range(3)]


Vs=[I,C_]+[var(x) for x in 'abd']
def absn(R):
    """phase rest R as runs -> shape items (with explicit minimal), or None"""
    o=[];vs=iter(Vs)
    for idx,(v,n) in enumerate(R):
        if v>=72:
            o+=[('L',1,Z,0)]; return o,True
        if v==6 and idx+1<len(R) and R[idx+1]==(0,2) and (idx+2>=len(R) or R[idx+2][0]>=72 or n>=8):
            # last block: generic if n>=3
            m=min(n,3); o+=[6]*m+([('W',next(vs,None))] if n>=3 else [])
            if idx+2<len(R): o+=[0,0,('L',1,Z,0)]; return o,True
            return o,False
        if v==5 and n>=4:
            o+=[5]*(2+n%2)+[('F',next(vs,None))]
        elif v==6 and n>=6: o+=[6]*2+[('W',next(vs,None))]
        elif n>=9: return None
        else: o+=[v]*n
    return o,False
def fr(n):
    s=dict(FR)[n]; return [6]*3+[K]+s if s else []


def vals(R):
    """sizes in the order absn hands out its variables"""
    v=[0]*len(V); vs=iter(Vs); rest=[]
    def put(x):
        i=next(k for k,c in enumerate(next(vs)) if c); v[i]=x
    for i,(a,n) in enumerate(R):
        if a>=72: v[3]=a; return v,R[i+1:],True,n
        if a==6 and i+1<len(R) and R[i+1]==(0,2) and (i+2>=len(R) or R[i+2][0]>=72 or n>=8):
            if n>=3: put(n-3)
            if i+2<len(R): v[3]=R[i+2][0]; return v,R[i+3:],True,R[i+2][1]
            return v,[],False,0
        if a==5 and n>=4: put((n-2-n%2)//2-1)
        elif a==6 and n>=6: put(n-2)
    return v,[],False,0


def dt(s,v): return sum(a*b for a,b in zip(s,v))
def newv(b,v):
    """v in branch b=(x,t,c) or None"""
    x,t,c=b; r=v[x]-c
    if r<0: return None
    w=list(v)
    if sum(t)==0: return w if r==0 else None
    if sum(map(bool,t))==1 and t[x]: 
        if r%t[x]: return None
        w[x]=r//t[x]; return w
    o=[i for i in range(len(t)) if t[i] and i!=x][0]
    r-=v[o]
    if r<0: return None
    w[x]=r; return w
def follow(items,v,e,maxn=40000):
    q,l,p,X='E',[1],HOME+items,(0,Z)
    for i in range(maxn):
        try: s=step(q,l,p,X,False,e)
        except Split as sp:
            sp=sp.args
            if sp[0]=='fresh':
                a=l[0]
                if sum(map(hasy,l+p))!=1 or X[1][3]: raise Stuck('fresh')
                v=list(v); v[3]+=5*dt(a[2],v); l=[('L',1,Z,a[3])]+l[1:]; continue
            for b in branches(sp):
                w=newv(b[0],v)
                if w is not None: break
            else: raise Exception((sp,v))
            assert dt(b[0][1],w)+b[0][2]==v[b[0][0]]
            v=w; z=b[0]; l,p,X=sub(l,*z),sub(p,*z),subX(X,*z); continue
        q,l,p,X=s
        if q=='E' and l==[1] and p[:6]==HOME: return norm(p[6:]),v,X[0]+dt(X[1],v),i
    raise Stuck('long')
def value(t,v):
    o=[]
    for x in t:
        if isn(x): o.append(x)
        elif x[0]=='B': o.append(6*(2*dt(x[1],v)+3)+x[2])
        elif x[0]=='L': o.append(x[1]*v[3]+5*dt(x[2],v)+x[3])
        elif x[0]=='F': o+=[5]*(2*dt(x[1],v)+2)
        else: o+=[6]*dt(x[1],v)
    return o
