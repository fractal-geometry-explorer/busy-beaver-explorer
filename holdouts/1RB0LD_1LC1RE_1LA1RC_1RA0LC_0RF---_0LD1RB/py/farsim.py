"""Exact Python mirror of tools/lean/TM/Open.lean (sides, pop/push, crossings, excursion, hand-back) for the table
transX = 1RB0LD_1RC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB.  It learns the crossing hints and the ports that the Lean run needs
and counts the rounds; Lean then repeats the run by itself."""
import sys
sys.set_int_max_str_digits(0)
T={'A':[('1','R','B'),('0','L','D')],'B':[('1','R','C'),('1','R','E')],'C':[('1','L','A'),('1','R','C')],
   'D':[('1','R','A'),('0','L','C')],'E':[('0','R','F'),None],'F':[('0','L','D'),('1','R','B')]}
# sides are Python lists used as stacks with the NEAREST item LAST (so pop/push are O(1)); items are [word, count]
def lit(u,s):
    if u: s.append([u,1])
def run(w,n,s):
    if n: s.append([w,n])
def runM(w,n,s):
    if s and s[-1][0]==w: s[-1][1]+=n
    else: run(w,n,s)
def pop(s):
    while s:
        w,n=s[-1]
        if w=='' or n==0: s.pop(); continue
        s.pop(); run(w,n-1,s); lit(w[1:],s); return w[0]
    return None
def push(b,s):
    if s and s[-1][1]==1: s[-1][0]=b+s[-1][0]
    else: s.append([b,1])
def peek(s,j):
    """first j cells without changing s (None if fewer are known)"""
    out=''; i=len(s)-1
    while len(out)<j and i>=0:
        w,n=s[i]
        if w and n: out+= w*n if len(w)*n<=j-len(out)+len(w) else w*((j-len(out))//len(w)+1)
        i-=1
    return out[:j] if len(out)>=j else None
def peel(j,s):
    u=''
    for _ in range(j):
        a=pop(s)
        if a is None: return None
        u+=a
    return u
def bsteps(n,l,r,q):
    l=list(l); r=list(r)
    for _ in range(n):
        if not r: return None
        t=T[q][int(r[0])]
        if t is None: return None
        w,mv,q2=t
        if mv=='R': l.insert(0,w); r.pop(0)
        else:
            if not l: return None
            b=l.pop(0); r[0]=w; r.insert(0,b)
        q=q2
    return ''.join(l),''.join(r),q
def splitX(hx,s):
    if hx:
        if len(s)>=2 and s[-1][1]==1: return s[-1][0],s[-2][0],s[-2][1],2
        return None
    if s: return '',s[-1][0],s[-1][1],1
    return None
class Cfg:
    def __init__(s,l,r,q): s.l=[list(x) for x in l]; s.r=[list(x) for x in r]; s.q=q
    def copy(s): return Cfg(s.l,s.r,s.q)
    def key(s): return (tuple(map(tuple,s.l)),tuple(map(tuple,s.r)),s.q)
def cross(c,right,hx,j,st):
    """crossR / crossL; returns True and changes c, or False and leaves c alone"""
    A=c.r if right else c.l; B=c.l if right else c.r
    sp=splitX(hx,A)
    if sp is None: return False
    x,w,n,k=sp
    w2=(x+w)[:len(w)]
    if x+w!=w2+x: return False
    u=peek(B,j)
    if u is None: return False
    res=bsteps(st,u,w2,c.q) if right else bsteps(st,w2,u,c.q)
    if res is None: return False
    ll,rr,q2=res
    if right:
        if rr!='' or q2!=c.q or ll[:len(u)]!=u: return False
        v=ll[len(u):]
    else:
        if ll!='' or q2!=c.q or rr[:len(u)]!=u: return False
        v=rr[len(u):]
    assert peel(j,B)==u
    for _ in range(k): A.pop()
    lit(x,A); runM(v,n,B); lit(u,B)
    return True
def hintkey(right,q,s):
    if len(s)>=2:
        (w2,n2),(w,n)=s[-2],s[-1]
        if n>=3: return (right,q,'',w),False
        if n==1 and n2>=3: return (right,q,w,w2),True
        return None
    if len(s)==1 and s[-1][1]>=3: return (right,q,'',s[-1][0]),False
    return None
class Far:
    def __init__(s): s.hints={}; s.ports={}; s.nstep=0; s.ncross=0; s.searched=set()
    def search(s,c,right,hx,key):
        A=c.r if right else c.l; B=c.l if right else c.r
        sp=splitX(hx,A)
        x,w,n,k=sp; w2=(x+w)[:len(w)]
        if x+w!=w2+x: return
        ck=(key,peek(B,24))
        if ck in s.searched: return
        s.searched.add(ck)
        for j in range(0,25):
            u=peek(B,j)
            if u is None: break
            if not right and j==0: continue
            for st in range(1,400):
                res=bsteps(st,u,w2,c.q) if right else bsteps(st,w2,u,c.q)
                if res is None: break
                ll,rr,q2=res
                if right and rr=='':
                    if q2==c.q and ll[:len(u)]==u: s.hints[key]=(j,st); return
                    break
                if (not right) and ll=='' and q2==c.q and rr[:len(u)]==u: s.hints[key]=(j,st); return
    def trycross(s,c):
        hk=hintkey(True,c.q,c.r)
        if hk is not None and hk[0] not in s.hints: s.search(c,True,hk[1],hk[0])
        if hk is not None and hk[0] in s.hints:
            j,st=s.hints[hk[0]]; return cross(c,True,hk[1],j,st)
        hk=hintkey(False,c.q,c.l)
        if hk is not None and hk[0] not in s.hints: s.search(c,False,hk[1],hk[0])
        if hk is not None and hk[0] in s.hints:
            j,st=s.hints[hk[0]]; return cross(c,False,hk[1],j,st)
        return False
    def ostep(s,c):
        a=pop(c.r)
        if a is None: return 'outR'
        t=T[c.q][int(a)]
        if t is None: push(a,c.r); return 'halt'
        w,mv,q2=t
        if mv=='R': push(w,c.l)
        else:
            b=pop(c.l)
            if b is None: return 'outL'
            push(w,c.r); push(b,c.r)
        c.q=q2; return 'cont'
    def excursion(s,c):
        n=0
        while True:
            n+=1
            if s.trycross(c): s.ncross+=1; continue
            r=s.ostep(c)
            if r=='cont': s.nstep+=1; continue
            return r,n
    def handback(s,c,pick):
        if c.r or not c.l: return False
        if c.l[-1][1]==1:
            if len(c.l)<2 or c.l[-1][0]=='': return False
            u=c.l[-1][0]; v=c.l[-2][0]
        else:
            u=''; v=c.l[-1][0]
        key=(c.q,u,v)
        if key not in s.ports: s.ports[key]=pick(v)
        q2,u2=s.ports[key]
        if u: c.l.pop()
        c.r=[[u2,1]]; c.q=q2; return True
def pick(v):
    """the far-ward crossing of a block of v handed back by the near end: state and the cells under and behind the head"""
    best=None
    for q in 'ABCDEF':
        for j in range(1,8):
            for bits in range(1<<j):
                u=format(bits,'0%db'%j)
                for st in range(1,200):
                    res=bsteps(st,v,u,q)
                    if res is None: break
                    ll,rr,q2=res
                    if ll=='' and q2==q and rr[:len(u)]==u:
                        if best is None or len(u)<len(best[1]): best=(q,u)
                        break
            if best and best[0]==q: break
    assert best,v
    return best
