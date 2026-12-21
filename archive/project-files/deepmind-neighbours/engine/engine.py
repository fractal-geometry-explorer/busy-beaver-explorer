"""Python port of the run-length engine in DeepMind's
M_1RB1RE_1LC1RB_1RA0LD_1RC0LB_0RFHHH_0LD1RA.lean (cryptids 3647718).
Words are tuples of 0/1, Runs are tuples of (word, count). Functions return None for Lean's `none`."""
W=(1,0,1,1,1,1,1,1,1)
U=(1,0,0,1,0,1,0,1,0,1,0)
def B(s): return tuple(1 if c=='I' else 0 for c in s)
Q0={0:"IOIIIIIOIIIIIOIIIIIIIIIIIIIIIIIIIIII",1:"IIIIIIIOIIIIIIIIIIIIIIIIIIIIII",2:"IOIIIIIOIIIIIIIIOIIIIIOIIIIIOIIIIIIIIIIIII",
3:"IIIIIIIIIIOIIIIIOIIIIIOIIIIIIIIIIIII",4:"IOIIIIIOIIIIIIIIIIIOIIIIIOIIIIIIIIIIIII",5:"IIIIIIIIIIIIIOIIIIIOIIIIIIIIIIIII",
6:"IOIIII",7:"IIIIIIIII",8:"IOIIIIIOIIIIIIIIIIIII",9:"IIIIIIIIIIIIIII",10:"IOIIIIIOIIIIIOIIIIIIIIIIIII",11:"IIIIIIIOIIIIIIIIIIIII",
12:"IOIIIIIOIIIIIIIIOIIII",13:"IIIIIIIIIIOIIII",14:"IOIIIIIOIIIIIIIIII",15:"IIIIIIIIIIII",16:"IOIIIIIOIIII",17:"IIIIII",
18:"IOIIIIIOIIIIIOIIII",19:"IIIIIIIOIIII",20:"IOIIIIIOIIIIIIIIIIIIIIII",21:"IIIIIIIIIIIIIIIIII"}
Q0={k:B(v) for k,v in Q0.items()}
def qQ(d):
    if d<=5: return (d+1)%6
    if d<=17: return 6 if d==17 else d+1
    return 18 if d==21 else d+1
def take(d): return 1 if d in (1,6,7,9,19) else 0
def qY(d): return 1 if d in (0,2,4,6,8,10,12,14,16,18,20) else 0
def qo(d): return 1 if d in (11,15,17,21) else 0
def qD(d): return 6 if d<=5 else (4 if d>=18 else 12)
def qM(d): return 1 if (d<=5 or d>=18) else 3
def qU(d): return 3 if d<=5 else (2 if d>=18 else 6)
def qy(d): return 0 if d<=5 else (1 if d>=18 else 3)
def qN(p,t):
    u=g=s=0
    for _ in range(t):
        u+=take(p); g+=qY(p); s+=qo(p); p=qQ(p)
    return (p,u,g,s)
def qF(p,t):
    per=qD(p); k,r=divmod(t,per)
    ph,u,g,s=qN(p,r)
    return (ph,k*qM(p)+u,k*qU(p)+g,k*qy(p)+s)
def qZ_open(t,xs):
    if not xs: return (0,[],t)
    if t==0: return (0,list(xs),0)
    (p,n)=xs[0]
    ph,u,g,s=qF(p,t)
    if u>n: return None
    r=qZ_open(s,xs[1:])
    if r is None: return None
    e,ys,uo=r
    return (g,[(ph,n-u+e)]+ys,uo)
def qZ_open_many(ts,ta,ea,xs,ua):
    for t in ts:
        r=qZ_open(t,xs)
        if r is None: return None
        e,ys,uo=r; ta+=t; ea+=e; xs=ys; ua+=uo
    return (ta,ea,xs,ua)
def append_qK(xs,e2,ys2):
    if not xs: return list(ys2) if e2==0 else None
    if len(xs)==1: p,n=xs[0]; return [(p,n+e2)]+list(ys2)
    r=append_qK(xs[1:],e2,ys2)
    return None if r is None else [xs[0]]+r
def qZ_segs(segs):
    if not segs: return None
    ts,xs=segs[0]
    if len(segs)==1:
        r=qZ_open_many(ts,0,0,xs,0)
        if r is None: return None
        t,e,ys,u=r
        return (t,e,list(xs),ys) if u==0 else None
    r1=qZ_open_many(ts,0,0,xs,0); r2=qZ_segs(segs[1:])
    if r1 is None or r2 is None: return None
    t1,e1,ys1,u1=r1; t2,e2,xs2,ys2=r2
    if u1!=t2: return None
    ys=append_qK(ys1,e2,ys2)
    return None if ys is None else (t1,e1,list(xs)+xs2,ys)

# ---- Runs (Python lists of (word tuple, count)) ----
def cons1(w,xs): return [(w,1)]+xs
def consN(w,n,xs): return xs if n==0 else [(w,n)]+xs
def push(w,n,xs):
    if not w or n==0: return xs
    if not xs: return [(w,n)]
    v,m=xs[0]
    if w==v: return [(w,n+m)]+xs[1:]
    return [(w,n)]+xs
def pop(xs):
    while True:
        if not xs: return (0,[])
        w,n=xs[0]
        if not w or n==0: xs=xs[1:]; continue
        b=w[0]; rest=w[1:]
        if n==1:
            if not rest: return (b,xs[1:])
            return (b,push(rest,1,xs[1:]))
        if not rest: return (b,[((b,),n-1)]+xs[1:])
        return (b,cons1(rest,[(w,n-1)]+xs[1:]))
def remove(w,xs):
    for b in w:
        b2,xs=pop(xs)
        if b!=b2: return None
    return xs
def strip_prefix(w,v):
    i=0
    while i<len(w) and i<len(v):
        if w[i]!=v[i]: return None
        i+=1
    return (w[i:],v[i:])
def remove_word(fuel,w,xs):
    while True:
        if fuel==0: return remove(w,xs)
        if not w: return xs
        if not xs: return remove(w,[])
        fuel-=1
        v,nv=xs[0]; ys=xs[1:]
        if nv==0: xs=ys; continue
        sp=strip_prefix(w,v)
        if sp is None: return None
        wr,vr=sp
        if not wr and not vr: return ys if nv==1 else [(v,nv-1)]+ys
        if not wr: return push(vr,1,ys) if nv==1 else cons1(vr,[(v,nv-1)]+ys)
        if not vr:
            w=wr; xs= ys if nv==1 else [(v,nv-1)]+ys; continue
        return None
def remove_fast(fuel,w,n,xs):
    while True:
        if fuel==0: return xs if n==0 else None
        if n==0: return xs
        fuel-=1
        if not xs: return None
        x,nx=xs[0]; ys=xs[1:]
        sp=strip_prefix(w,x)
        if sp is None: return None
        wr,xr=sp
        if not wr and not xr:
            if nx<=n:
                if nx==n: return ys
                n-=nx; xs=ys; continue
            return [(x,nx-n)]+ys
        if not xr:   # x proper prefix of w
            if nx==1:
                if not ys: return None
                v,m=ys[0]; ys2=ys[1:]
                if v==wr+x:
                    if not (m<=n): return cons1(x,[(v,m-n)]+ys2)
                    if m==n: return push(x,1,ys2)
                    if m+1==n: return remove_word(16,wr,ys2)
                    if m+2==n: return remove_word(16,wr+w,ys2)
                    n-=m; xs=push(x,1,ys2); continue
                zs=remove_word(16,wr,ys)
                if zs is None: return None
                n-=1; xs=zs; continue
            zs=remove_word(16,w,xs)
            if zs is None: return None
            n-=1; xs=zs; continue
        if not wr:   # w proper prefix of x
            if nx==1: xs=push(xr,1,ys); n-=1; continue
            if nx==0: return None
            xs=cons1(xr,[(x,nx-1)]+ys); n-=1; continue
        return None
def zeros(xs): return all(all(b==0 for b in w) for w,_ in xs)
def qk(d,c):
    l,r,q,dd=c
    if d=='L' and dd=='R':
        b,r2=pop(r); return (push((b,),1,l),r2,q,'L')
    if d=='R' and dd=='L':
        b,l2=pop(l); return (l2,push((b,),1,r),q,'R')
    return c
def qA(s,n,l,r):
    q,d,si,so,ctx=s
    if d=='L':
        r2=remove_word(16,ctx,r); l2=remove_fast(16,si,n,l)
        if r2 is None or l2 is None: return None
        r1=push(so,n,r2)
        return (l2,r1) if not ctx else (l2,cons1(ctx,r1))
    l2=remove_word(16,ctx,l); r2=remove_fast(16,si,n,r)
    if l2 is None or r2 is None: return None
    l1=push(so,n,l2)
    return (l1,r2) if not ctx else (cons1(ctx,l1),r2)
def use_scan(s,n,c):
    if c[2]!=s[0]: return None
    zl,zr,_,_=qk(s[1],c)
    r=qA(s,n,zl,zr)
    return None if r is None else (r[0],r[1],s[0],s[1])
def remove_one(w,xs):
    if xs and xs[0][1]==1 and xs[0][0]==w: return xs[1:]
    return remove_word(16,w,xs)
def remove_exact(w,n,xs):
    if n==0: return xs
    if not xs: return None
    v,m=xs[0]; ys=xs[1:]
    if w==v:
        if not (m<=n): return [(v,m-n)]+ys
        if n==m: return ys
        return remove_fast(16,w,n-m,ys)
    if n==1: return remove_word(16,w,xs)
    return remove_fast(16,w,n,xs)
def qm(ks,r):
    for p,n in ks:
        r=remove_one(Q0[p],r)
        if r is None: return None
        r=remove_exact(W,n,r)
        if r is None: return None
    return r
def qL(ks,r):
    for p,n in reversed(ks):
        if n==0: r=push(Q0[p],1,r)
        else: r=cons1(Q0[p],push(W,n,r))
    return r
def step_many(txs,k,r0):
    for segs in txs:
        z=qZ_segs(segs)
        if z is None: return None
        _,e,xs,ys=z
        r1=qm(xs,r0)
        if r1 is None: return None
        k+=e; r0=qL(ys,r1)
    return (k,r0)
UREV=tuple(reversed(U))
def qC_many(k,txs,c):
    if c[2]!=3: return None
    zl,zr,_,_=qk('R',c)
    l0=remove_one(UREV,zl); r0=remove_exact(W,k,zr)
    if l0 is None or r0 is None: return None
    if not zeros(l0): return None
    sm=step_many(txs,k,r0)
    if sm is None: return None
    ke,rf=sm
    return (zl,consN(W,ke,rf),3,'R')
def push_runs(xs,ys):
    for w,n in reversed(xs): ys=push(w,n,ys)
    return ys
def apply_macro(m,c):
    q1,d1,lin,rin,q2,d2,lout,rout=m
    if c[2]!=q1: return None
    zl,zr,_,_=qk(d1,c)
    l2=remove_word(16,lin,zl); r2=remove_word(16,rin,zr)
    if l2 is None or r2 is None: return None
    return (push_runs(lout,l2),push_runs(rout,r2),q2,d2)
GL=B("OOIO"); GR=B("IOIIOIIIIIOIIIIIIO")
def qJ(c):
    if c[2]!=0: return False
    zl,zr,_,_=qk('L',c)
    a=remove_word(16,GL,zl); b=remove_word(16,GR,zr)
    return a is not None and b is not None and zeros(b)
class Engine:
    def __init__(s,macros,scans): s.M=macros; s.S=scans
    def exec_cmd(s,cmd,c):
        _,name,args=cmd
        if name==2: name='s2'
        if name=='m': return apply_macro(s.M[args[0]],c)
        if name=='b': return qC_many(args[0],args[1],c)
        if name=='s': return use_scan(s.S[args[0]],args[1],c)
        if name=='s2':
            s1,s2,ns=args
            for n1,n2 in ns:
                c=use_scan(s.S[s1],n1,c)
                if c is None: return None
                c=use_scan(s.S[s2],n2,c)
                if c is None: return None
            return c
        if name=='ms':
            for m,sc,n in args[0]:
                c=apply_macro(s.M[m],c)
                if c is None: return None
                c=use_scan(s.S[sc],n,c)
                if c is None: return None
            return c
        if name=='ms2':
            s1,s2,ns=args
            for m,n1,n2 in ns:
                c=apply_macro(s.M[m],c)
                if c is None: return None
                c=use_scan(s.S[s1],n1,c)
                if c is None: return None
                c=use_scan(s.S[s2],n2,c)
                if c is None: return None
            return c
        raise ValueError(name)
    def run(s,cmds,c):
        for i,cmd in enumerate(cmds):
            c2=s.exec_cmd(cmd,c)
            if c2 is None: return None,i
            c=c2
        return c,len(cmds)
def norm(c):
    l,r,q,d=c; return ([(tuple(w),n) for w,n in l],[(tuple(w),n) for w,n in r],q,d)
