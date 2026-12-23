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
def take(w, bits):
    c=0; n=len(w)
    while bits[c*n:(c+1)*n]==w: c+=1
    return c, bits[c*n:]
def expose(Rt):
    if Rt and Rt[0][0]=='P':
        return push(('b',Pw(Rt[0][1])), push(('P',Rt[0][1],Rt[0][2]-1), Rt[1:]))
    return Rt
def turnB(n):
    Lt,Rt,q=n
    if q!='B': return None
    l=strip((1,1),Rt); r=after((1,1),Lt)
    if l is None or r is None or not r or r[0][0]!='D': return None
    d=r[0][1]
    STAT['turnB']=STAT.get('turnB',0)+1
    return (push(('b',(0,1,0,0)),push(('D',d,r[0][2]-1),r[1:])), push(('b',(1,)+(1,0)*(d+1)),l), 'E')
def evenB(n):
    Lt,Rt,q=n
    if q!='B': return None
    l=strip((1,1),Rt); r=after((1,1,1),Lt)
    if l is None or r is None or not r or r[0][0]!='D': return None
    d=r[0][1]
    STAT['evenB']=STAT.get('evenB',0)+1
    return (push(('b',(1,1,1,0)),push(('D',d,r[0][2]-1),r[1:])), push(('b',(1,0)*(d+2)),l), 'B')
def leftB(n):
    Lt,Rt,q=n
    if q not in 'BC' or not Rt or Rt[0][0]!='b': return None
    r=after((1,1) if q=='B' else (1,1,0,0),Lt)
    if r is None: return None
    a,w=take((1,0),Rt[0][1])
    if a==0 or w[:1]!=(1,): return None
    STAT['left'+q]=STAT.get('left'+q,0)+1
    return (push(('b',(1,1)),push(('D',a-1 if q=='B' else a,1),r)), push(('b',w[1:]),Rt[1:]), 'B')
def scanB(n):
    Lt,Rt,q=n
    if q!='B' or not Rt or Rt[0][0]!='b': return None
    a,w=take((0,1),Rt[0][1])
    if a==0: return None
    STAT['scanB']=STAT.get('scanB',0)+1
    return (push(('b',(1,1)*a),Lt), push(('b',w),Rt[1:]), 'B')
def bitsB(n):
    Lt,Rt,q=n
    if q!='B' or not Rt or Rt[0][0]!='b': return None
    w=Rt[0][1]
    if w[:6]==(0,0,1,1,0,1):
        r=after((1,1),Lt)
        if r is None: return None
        STAT['collB']=STAT.get('collB',0)+1
        if r and r[0][0]=='D': r=push(('D',r[0][1]+2,1),push(('D',r[0][1],r[0][2]-1),r[1:]))
        else: r=push(('b',(1,1,1,1)),r)
        return (push(('b',(1,1,0,0)),r), push(('b',w[6:]),Rt[1:]), 'C')
    a,v=take((1,0),w)
    if a>=1 and v[:5]==(0,1,1,0,1):
        r=after((1,1),Lt)
        if r is None: return None
        STAT['finB']=STAT.get('finB',0)+1
        return (push(('b',(1,1,0,0)),push(('D',a,1),r)), push(('b',v[5:]),Rt[1:]), 'C')
    return None
def loop(n):
    Lt,Rt,q=n
    if q not in 'BC': return None
    r=after((1,1) if q=='B' else (1,1,0,0),Lt)
    if r is None: return None
    Rt=expose(Rt)
    if not Rt or Rt[0][0]!='b': return None
    b,w1=take((1,0),Rt[0][1]); c,w2=take((1,1,1),w1)
    if c==0 or (q=='B' and b==0): return None
    x=callsF(c,r)
    if x is None or x[0]==0 or x[0]>c: return None
    hd,s=x
    STAT['loop'+q]=STAT.get('loop'+q,0)+1
    b2=b if q=='B' else b+1
    return (push(('b',(1,1)),s), push(('b',(1,0)*b2+(1,1,1)*(c-hd)+w2), Rt[1:]), 'B')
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
        r2=after((0,1,0,0,1,0,1,0),Lt)
        if r2 and r2[0][0]=='D':
            d=r2[0]
            STAT['paired']=STAT.get('paired',0)+1
            return (push(('b',(0,1,0,0)),push(('D',d[1],d[2]-1),r2[1:])), push(('b',(1,)+(1,0)*d[1]+(1,1,0,1,1,0,1)),lrest), 'E')
        r2=after((0,1,0,0,1),Lt)
        if r2 and r2[0][0]=='D':
            d=r2[0]
            STAT['even']=STAT.get('even',0)+1
            return (push(('b',(1,1)),push(('D',d[1]+1,1),push(('b',(1,0)),push(('D',d[1],d[2]-1),r2[1:])))), lrest, 'B')
        if r and r[0][0]=='D':
            aa=r[0][1]; r1=push(('D',aa,r[0][2]-1),r[1:])
            if r1 and r1[0][0]=='D':
                m=r1[0][1]; rest=push(('b',(1,0)),push(('D',m,r1[0][2]-1),r1[1:]))
                STAT['defect%d'%min(aa,2)]=STAT.get('defect%d'%min(aa,2),0)+1
                if aa==0: return (push(('b',(1,1,0,0)),push(('D',m+2,1),rest)), [('b',(1,))]+lrest if False else lrest, 'C')
                if aa==1: return (push(('b',(1,1)),push(('D',0,2),push(('D',m+1,1),rest))), lrest, 'B')
                return (push(('b',(0,1,0,0)),rest), push(('b',(1,)+(1,0)*(m+2)+(1,1)*(aa-2)+(1,0,1,1,0,1)),lrest), 'E')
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
    if m is None: m=loop(n)
    if m is None: m=turnB(n)
    if m is None: m=evenB(n)
    if m is None: m=leftB(n)
    if m is None: m=scanB(n)
    if m is None: m=bitsB(n)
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
