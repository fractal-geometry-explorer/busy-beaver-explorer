"""Visits of the left end on a list whose end need not be known: `step` raises Read when it needs more of the list and Split when it needs
to know more about a size.  Items: (k, c, t), k in '6','5' (rows of c + t.v sixes/fives) or 'n' (one number c + t.v); t is a sorted
tuple of (variable, coefficient).  usage: python3 tails.py 12000      compares with lists.py on random lists with random sizes (35 s)"""
import random
import sys
from collections import Counter
import lists
from math import gcd
class Stuck(Exception): pass
class Halt(Exception): pass
class Read(Exception): pass
class Split(Exception): pass
_n=[0]
def fresh(): _n[0]+=1; return _n[0]
def tadd(s,t,m=1):
    if not t: return s
    d=dict(s)
    for x,a in t:
        b=d.get(x,0)+a*m
        if b: d[x]=b
        else: d.pop(x,None)
    return tuple(sorted(d.items()))
def it(k,c,t=()):
    if k=='n':
        if t:
            if c<7: raise Split('low',t[0][0])
        elif c in(5,6): return (str(c),1,())
        return ('n',c,t)
    if t and c<1: raise Split('low',t[0][0])
    return (k,c,t)
def norm(l):
    o=[]
    for a in l:
        if a[0]!='n':
            if a[1]==0 and not a[2]: continue
            if o and o[-1][0]==a[0]: b=o[-1]; o[-1]=(a[0],a[1]+b[1],tadd(b[2],a[2])); continue
        o.append(a)
    return o
def num(c): return it('n',c)
Z6=lambda n:('6',n,())
def pop(l,end):
    """first number (as an 'n' style (c,t)) and the rest."""
    if not l:
        if end: return (0,()),[]
        raise Read
    a=l[0]
    if a[0]=='n': return (a[1],a[2]),l[1:]
    if a[1]<1: raise Split('low',a[2][0][0])
    return (int(a[0]),()),([(a[0],a[1]-1,a[2])] if a[1]>1 or a[2] else [])+l[1:]
def bump(l,k,end,t=()):
    (c,s),r=pop(l,end); return [it('n',c+k,tadd(s,t))]+r
def zero(a): return a[0]=='n' and a[1]==0 and not a[2]
def half(a):
    for x,b in a[2]:
        if b%2: raise Split('mod',x,2)
    return a[1]//2,tuple((x,b//2) for x,b in a[2])
def mini(a,b):
    """min of two (c,t): which is it: 0 = a, 1 = b"""
    d=tadd(a[1],b[1],-1); c=a[0]-b[0]
    P=[x for x,k in d if k>0]; M=[x for x,k in d if k<0]
    if P and M: raise Split('cmp',P[0],M[0])
    if P: 
        if c>=0: return 1
        raise Split('low',P[0])
    if M:
        if c<=0: return 0
        raise Split('low',M[0])
    return 0 if c<=0 else 1
def sub2(a,b,m=1): return (a[0]-m*b[0],tadd(a[1],b[1],-m))
def step(q,l,p,end):
    """l: left list (complete, ends at the left end); p: right list, unread beyond its end unless `end`."""
    for a in l:
        if a[1]==0 and a[2] and a[0]!='n': raise Split('low',a[2][0][0])
    for a in p:
        if a[1]==0 and a[2] and a[0]!='n': raise Split('low',a[2][0][0])
    if q=='A':
        # rounds over the pieces
        if len(l)>2 and l[0]==('n',1,()) and l[1]==('6',1,()) and l[2][0]=='5' and (l[2][1]>1 or l[2][2]):
            if not p and not end: raise Read
            if p and p[0][0]=='6':
                i=0
                while i<len(p) and (p[i][0]=='6' or p[i]==('n',4,())): i+=1
                if len(p)<i+3 and not end and all(zero(x) for x in p[i:]): raise Read
                if len(p)>=i+3 and zero(p[i]) and zero(p[i+1]) and not zero(p[i+2]):
                    m=half(l[2]); f=l[2]
                    if i==1:
                        w=p[0]; u=m
                        pre=[('6',w[1]+u[0],tadd(w[2],u[1]))]
                    elif p[i-1][0]=='6':
                        w=p[i-1]; T=(w[1],w[2]); u=T if mini(m,T) else m
                        pre=norm([('6',2*u[0],tadd((),u[1],2))]+p[:i-1]+[it0('6',w[1]-u[0],tadd(w[2],u[1],-1))])
                    else: u=None
                    if u and (u[0] or u[1]):
                        D,r=pop(p[i+2:],end)
                        return 'A',norm([l[0],l[1],it0('5',f[1]-2*u[0],tadd(f[2],u[1],-2))]+l[3:]),norm(pre+p[i:i+2]+[it('n',D[0]+5*u[0],tadd(D[1],u[1],5))]+r)
        if not p and not end: raise Read
        if p and not zero(p[0]) and l and l[0]==('n',1,()):
            return 'A',[l[0]]+norm([p[0]]+l[1:]),p[1:]
        a,r=pop(p,end)
        if a!=(0,()):
            (c,t),s=pop(l,True)
            return 'A',[('n',1,())]+norm([it('n',c+a[0]-1,tadd(t,a[1]))]+s),r
        b,r=pop(r,end)
        if b==(0,()): return 'C',norm(bump(l,1,True)),norm(bump(r,1,end))
        return 'E',norm(bump(l,1,True)),norm([num(0),it('n',b[0]-1,b[1])]+r)
    if q=='C':
        # a row of pieces behind words
        if l and l[0][0]=='6' and len(l)>1 and l[1][0]=='5' and (l[1][1]>1 or l[1][2]):
            m=half(l[1])
            if m[0] or m[1]:
                D,r=pop(p,end); w=l[0]; f=l[1]
                return 'C',norm([('6',w[1]+m[0],tadd(w[2],m[1])),it0('5',f[1]-2*m[0],tadd(f[2],m[1],-2))]+l[2:]),norm([it('n',D[0]+5*m[0],tadd(D[1],m[1],5))]+r)
        if l and l[0][0]=='6' and (l[0][1]>1 or l[0][2]):
            # x+1 words, then a number >= 2 (a single piece or another number)
            w=l[0]
            c,s=pop(l[1:],True)
            if c[0]>=2: 
                return 'C',norm([it('n',c[0]-1,c[1])]+s),norm([num(4),('6',w[1]-1,w[2]),num(0),num(0)]+bump(p,1,end))
        if len(l)>1 and l[0]==('5',1,()) and l[1][0]=='6':
            if not p and not end: raise Read
            if p and p[0]==('n',4,()):
                c,s=pop(l[2:],True); w=l[1]
                if c[0]>=2: return 'C',norm([it('n',c[0]-1,c[1])]+s),norm([num(4),('6',w[1]+1,w[2])]+p[1:])
        (c,t),r=pop(l,True)
        if t or c>=7:
            for x,b in t:
                if b%12: raise Split('mod',x,12//gcd(12,b))
            if t and c<7: raise Split('low',t[0][0])
            r1=(c-1)%6+1; n=(c-r1)//6
            return 'C',norm([num(r1)]+r),norm([num(4),it0('5',n-1,tuple((x,b//6) for x,b in t))]+bump(p,1,end))
        if c==0: raise Halt
        if c==1: return 'E',r,norm(bump(p,2,end))
        if c==2: return 'C',r,norm(bump(p,3,end))
        if c==3: return 'E',norm(bump(r,2,True)),norm([num(0)]+bump(p,1,end))
        if c==4: return 'A',norm(bump(r,1,True)),norm([num(1)]+bump(p,2,end))
        if c==5: return 'E',norm(bump(r,1,True)),norm([num(0)]*3+bump(p,2,end))
        return 'E',norm(bump(r,1,True)),norm([num(0)]*5+bump(p,1,end))
    (c,t),r=pop(l,True)
    if c==0: return 'A',norm(bump(r,1,True)),p
    if c==1: return 'A',norm(bump(r,1,True)),norm(bump(p,1,end))
    if c==2: return 'E',norm(bump(r,1,True)),norm([num(0),num(0)]+p)
    return 'A',norm([it('n',c-2,t)]+r),norm([num(1)]+p)
def it0(k,c,t=()):
    if t and c<0: raise Split('low',t[0][0])
    return (k,c,t)
def sub(l,x,t,c):
    """variable x becomes t.v + c"""
    o=[]
    for a in l:
        for y,b in a[2]:
            if y==x: o.append((a[0],a[1]+b*c,tadd(tuple(z for z in a[2] if z[0]!=x),t,b))); break
        else: o.append(a)
    return norm([it('n',a[1]) if a[0]=='n' and not a[2] and a[1] in(5,6) else a for a in o])
def branches(s):
    if s[0]=='low': x=s[1]; return [(x,(),0),(x,((x,1),),1)]
    if s[0]=='mod': x,m=s[1:]; return [(x,((x,m),),i) for i in range(m)]
    x,y=s[1:]; return [(y,((x,1),(y,1)) if x<y else ((y,1),(x,1)),0),(x,((x,1),(y,1)) if x<y else ((y,1),(x,1)),1)]
HOME=[num(0),num(0),num(0),('6',1,()),num(4),('5',1,())]
def start(p): return 'E',[('n',1,())],norm(HOME+p)
def home(q,l,p):
    """The list behind the prefix when the head is back at the left end."""
    if q=='E' and l==[('n',1,())] and len(p)>5 and all(map(zero,p[:3])) and p[3]==('6',1,()) and p[4]==('n',4,()) and p[5][0]=='5':
        a=p[5]; return ([('5',a[1]-1,a[2])] if a[1]>1 or a[2] else [])+p[6:]


def ev(p,v,budget=5000):
    q,l,p=start(p)
    for i in range(budget):
        try: q,l,p=step(q,l,p,True); h=home(q,l,p)
        except Split as s:
            for x,t,c in branches(s.args):
                r=v[x]-c
                if s.args[0]=='low': ok=(r==0 if not t else r>=0); w=max(r,0)
                elif s.args[0]=='mod': ok=r%t[0][1]==0; w=r//t[0][1]
                else: o=[y for y,_ in t if y!=x][0]; w=r-v[o]; ok=w>=0
                if ok: v[x]=w; l=sub(l,x,t,c); p=sub(p,x,t,c); break
            else: raise Exception(s.args,v)
            continue
        if h is not None: return h,i
    return 'long',i
def flat(p,v):
    o=[]
    for k,c,t in p:
        n=c+sum(b*v[x] for x,b in t); o+= [n] if k=='n' else [int(k)]*n
    while o and o[-1]==0:o.pop()
    return o
def direct(l):
    s=('E',[1],[0,0,0,6,4,5]+l)
    for i in range(10**6):
        s=lists.step(s)
        if s is None: return 'halt'
        if s[0]=='E' and list(s[1])==[1] and list(s[2][:6])==[0,0,0,6,4,5]:
            o=list(s[2][6:])
            while o and o[-1]==0:o.pop()
            return o
if __name__=='__main__':
    rnd=random.Random(1); C=Counter()
    for n in range(int(sys.argv[1])):
        v={}; p=[]
        for _ in range(rnd.randrange(1,14)):
            k=rnd.choice('66655nnnnzz4444')
            if k in'65n': x=fresh(); v[x]=rnd.randrange(rnd.choice([3,60])); a=(k,rnd.randrange(1,3) if k!='n' else rnd.choice([18,19,25,7]),((x,1),))
            else: a=num(0 if k=='z' else 4)
            p.append(a)
            if k=='z' and rnd.random()<.7: p.append(num(0))
        p=norm(p); a=flat(p,v); d=direct(a)
        try: h,i=ev(p,v); e=flat(h,v) if h!='long' else h
        except Halt: e='halt';i=0
        C[e==d]+=1
        if e!=d and C[False]<4: print(a,'\n  ',d,'\n  ',e)
    print(C)
