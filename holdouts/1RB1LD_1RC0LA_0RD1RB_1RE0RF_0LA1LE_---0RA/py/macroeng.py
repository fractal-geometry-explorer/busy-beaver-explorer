"""Python prototype of the macro engine of lean/Engine.lean (cell steps plus the run rules), with a check.

usage: python3 holdouts/MACHINE/py/macroeng.py N          N moves from blank tape; prints the tape size and rule counts
       python3 holdouts/MACHINE/py/macroeng.py N check    the same, and every run rule applied is replayed cell by cell

Here a move is one cell step or one run rule (the Lean engine counts a cell step with the rules after it as one move).
The tape is two lists of items, nearest the head first: ('b', cells) or (kind, n, k) for the word D n, S n, PL n
('P') or 110 ('Z') repeated k times.  This was the tool for finding which rules the engine needs; the proofs are in
Lean and do not use it.
"""
import sys
TR = {('A',0):(1,1,'B'),('A',1):(1,-1,'D'),('B',0):(1,1,'C'),('B',1):(0,-1,'A'),('C',0):(0,1,'D'),('C',1):(1,1,'B'),
      ('D',0):(1,1,'E'),('D',1):(0,1,'F'),('E',0):(0,-1,'A'),('E',1):(1,-1,'E'),('F',1):(0,1,'A')}
def Dw(n): return (1,)+(1,1)*n+(0,0)
def Sw(n): return (1,0)*(1+n)+(1,)
def Pw(n): return (1,0)*(n+4)+(1,1)*n+(1,0,1,1,0,1)
W = {'D':Dw,'S':Sw,'P':Pw,'Z':lambda n:(1,1,0)}
def push(it, xs):
    """push item onto front of list xs (returns new list); merge"""
    if it[0]=='b':
        if not it[1]: return xs
        if xs and xs[0][0]=='b': return [('b', it[1]+xs[0][1])]+xs[1:]
        return [it]+xs
    k=it[2]
    if k==0: return xs
    if xs and xs[0][0]==it[0] and xs[0][1]==it[1]: return [(it[0],it[1],k+xs[0][2])]+xs[1:]
    return [it]+xs
def pop(xs):
    if not xs: return 0, xs
    it=xs[0]
    if it[0]=='b':
        b=it[1][0]; return b, push(('b',it[1][1:]), xs[1:])
    w=W[it[0]](it[1])
    return w[0], push(('b',w[1:]), push((it[0],it[1],it[2]-1), xs[1:]))
def raw(n):
    Lt,Rt,q=n
    b,Rt2=pop(Rt)
    if (q,b) not in TR: return None
    w,d,q2=TR[(q,b)]
    if d==1: return (push(('b',(w,)),Lt), Rt2, q2)
    c,Lt2=pop(Lt)
    return (Lt2, push(('b',(c,w)),Rt2), q2)
def strip(pre, xs):
    """xs starts with bits item having prefix pre -> rest items"""
    if xs and xs[0][0]=='b' and xs[0][1][:len(pre)]==pre:
        return push(('b',xs[0][1][len(pre):]), xs[1:])
    return None
def tokD(bits):
    """parse one D word from the front of a bit tuple: 1^(2n+1) 0 0"""
    i=0
    while i<len(bits) and bits[i]==1: i+=1
    if i%2==1 and bits[i:i+2]==(0,0): return (i-1)//2, bits[i+2:]
    return None
def retok(xs):
    if not xs or xs[0][0]!='b': return xs
    bits=xs[0][1]; ds=[]
    while True:
        t=tokD(bits)
        if t is None: break
        ds.append(t[0]); bits=t[1]
    out=push(('b',bits),xs[1:])
    for n in reversed(ds): out=push(('D',n,1),out)
    return out
def after(pre, xs):
    r=strip(pre,xs)
    return None if r is None else retok(r)
def callsF(h, r):
    if not r: return h, [('D',0,2*h)]
    if r==[('b',(1,))]: return h, [('D',0,2*h),('b',(1,))]
    if r[0][0]!='D': return None
    j,k=r[0][1],r[0][2]
    t=after((1,0),r[1:])
    if t and t[0][0]=='D' and t[0][1]==0 and t[0][2]>=2:
        kd=t[0][2]; hd=min(h,kd//2)
        s=push(('D',0,kd-2*hd), t[1:])
        s=push(('b',(1,0)), s)
        for it in [('D',2,1),('D',3,hd-1),('D',j+1,1),('D',j,k-1)]: s=push(it,s)
        return hd, s
    x=callsF(h, r[1:])
    if x is None: return None
    return x[0], push(r[0], x[1])
STAT={}
def macro(n):
    Lt,Rt,q=n
    if q=='E' and Rt and Rt[0][0]=='b' and Rt[0][1][0]==0 and Lt and Lt[0][0]=='D' and Lt[0][1]==0:
        STAT['Z']=STAT.get('Z',0)+1
        return (Lt[1:], [('b',(0,))]+push(('Z',0,Lt[0][2]),push(('b',Rt[0][1][1:]),Rt[1:])), 'E')
    if q=='E' and Rt and Rt[0][0]=='b' and Rt[0][1][0]==1:
        lrest=push(('b',Rt[0][1][1:]),Rt[1:])
        r=after((0,1,0,0),Lt)
        if r and r[0][0]=='D':
            d=r[0]
            STAT['right']=STAT.get('right',0)+1
            return (push(('b',(0,1,0,0)),r[1:]), [('b',(1,))]+push(('S',d[1],d[2]),lrest), 'E')
        r=after((0,1,0,0,1,0),Lt)
        if r and r[0][0]=='D' and r[0][1]>=2 and r[0][2]>=2:
            d=r[0]
            STAT['pairs']=STAT.get('pairs',0)+1
            return (push(('b',(0,1,0,0,1,0)),push(('D',d[1],d[2]%2),r[1:])), [('b',(1,))]+push(('P',d[1]-2,d[2]//2),lrest), 'E')
        return None
    if q=='B' and Rt and Rt[0][0]=='S':
        r=after((1,1),Lt)
        if r is None: return None
        STAT['left']=STAT.get('left',0)+1
        return (push(('b',(1,1)),push(('D',Rt[0][1],Rt[0][2]),r)), Rt[1:], 'B')
    if q=='C' and Rt and Rt[0][0]=='Z':
        r=after((1,1,0,0),Lt)
        if r is None: return None
        STAT['ZJ']=STAT.get('ZJ',0)+1
        return (push(('b',(1,1,0,0)),push(('D',0,Rt[0][2]),r)), Rt[1:], 'C')
    if q in 'BC' and Rt and Rt[0][0]=='P' and Rt[0][1]%3==1:
        pn,k=Rt[0][1],Rt[0][2]; n3=(pn-1)//3; sh=1+2*n3
        r=after((1,1) if q=='B' else (1,1,0,0),Lt)
        if r is None: return None
        x=callsF(k*sh, r)
        if x is None: return None
        k2=x[0]//sh
        if k2==0: return None
        if k2<k:
            x=callsF(k2*sh, r)
            if x is None or x[0]!=k2*sh: return None
        s=x[1]
        if q=='B': s=push(('D',6+3*n3,k2-1),push(('D',5+3*n3,1),s))
        else: s=push(('D',6+3*n3,k2),s)
        STAT['ret'+q]=STAT.get('ret'+q,0)+1
        return (push(('b',(1,1,0,0)),s), push(('P',pn,k-k2),Rt[1:]), 'C')
    return None
def F(n):
    m=macro(n)
    if m is not None: return m,True
    r=raw(n)
    return r,False
def size(xs): return sum(len(it[1]) if it[0]=='b' else len(W[it[0]](it[1]))*it[2] for it in xs)
def flat(xs):
    o=[]
    for it in xs:
        if it[0]=='b': o+=it[1]
        else: o+=W[it[0]](it[1])*it[2]
    return o
def trim(l):
    while l and l[-1]==0: l=l[:-1]
    return l
def direct(l,r,q,maxn,target):
    """run direct TM from lists until equals target (l,r,q) trimmed; return steps or None"""
    l=list(l); r=list(r)
    for t in range(1,maxn+1):
        b=r.pop(0) if r else 0
        if (q,b) not in TR: return None
        w,d,q=TR[(q,b)]
        if d==1: l.insert(0,w)
        else:
            c=l.pop(0) if l else 0
            r.insert(0,w); r.insert(0,c)
        if q==target[2] and trim(l)==target[0] and trim(r)==target[1]: return t
    return None
if __name__=='__main__':
    N=int(float(sys.argv[1])); check=len(sys.argv)>2 and sys.argv[2]=='check'
    n=([],[],'A'); nm=0; nr=0
    for i in range(N):
        n2,ism=F(n)
        if n2 is None: print('HALT at',i); break
        if ism:
            nm+=1
            if check:
                a=(trim(flat(n[0])),trim(flat(n[1])),n[2]); b=(trim(flat(n2[0])),trim(flat(n2[1])),n2[2])
                t=direct(a[0],a[1],a[2],40000000,b)
                if t is None: print("MISMATCH at",i); sys.exit(1)
        else: nr+=1
        n=n2
    import math
    sz=size(n[0])+size(n[1])
    print('moves',N,'macro',nm,'raw',nr,'cells ~2^%.1f'%math.log2(max(sz,1)),STAT, 'items',len(n[0]),len(n[1]))
