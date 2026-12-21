# Python port of the executable part of DeepMind's certificate engine for
# 1RB1RE_1LC1RB_1RA0LD_1RC0LB_0RF---_0LD1RA (cryptids, M_1RB1RE_..._0LD1RA.lean).
# Faithful transcription; Runs = list of (word tuple, count).
import re, sys
sys.setrecursionlimit(100000)
from parse import load, SRC
WORDS,MACROS,SCANS,CFGS,CHUNKS=load()
I,O=1,0
W=(I,O,I,I,I,I,I,I,I); H_L=(O,I,O,I,O,I,O,I,O); H_R=(I,O,I,I,I,I); U=(I,O,O,I,O,I,O,I,O,I,O)
_L=open(SRC).read()
Q0={}
for m in re.finditer(r'\| \.D(\d+) => (\[[IO,]*\])',_L[_L.index('def q0'):_L.index('def qQ')]):
    Q0['D'+m.group(1)]=tuple(int(c=='I') for c in re.findall('[IO]',m.group(2)))
QQ={**{f'D{i}':f'D{(i+1)%6}' for i in range(6)},**{f'D{i}':f'D{6+(i-6+1)%12}' for i in range(6,18)},**{f'D{i}':f'D{18+(i-18+1)%4}' for i in range(18,22)}}
def take(p): return 1 if p in ('D1','D6','D7','D9','D19') else 0
def qY(p): return 1 if int(p[1:])%2==0 else 0
def qo(p): return 1 if p in ('D11','D15','D17','D21') else 0
def grp(p):
    i=int(p[1:]); return 0 if i<6 else (2 if i>=18 else 1)
def qD(p): return (6,12,4)[grp(p)]
def qM(p): return (1,3,1)[grp(p)]
def qU(p): return (3,6,2)[grp(p)]
def qy(p): return (0,3,1)[grp(p)]

def push(w,n,xs):
    if len(w)==0 or n==0: return xs
    if not xs: return [(w,n)]
    v,m=xs[0]
    if w==v: return [(w,n+m)]+xs[1:]
    return [(w,n)]+xs
def cons1(w,xs): return [(w,1)]+xs
def consN(w,n,xs): return xs if n==0 else [(w,n)]+xs
def pop(xs):
    while True:
        if not xs: return (O,[])
        w,n=xs[0]
        if len(w)==0 or n==0: xs=xs[1:]; continue
        b=w[0]; rest=w[1:]; ys=xs[1:]
        if n==1:
            return (b,ys) if not rest else (b,push(rest,1,ys))
        if not rest: return (b,[((b,),n-1)]+ys)
        return (b,cons1(rest,[(w,n-1)]+ys))
def remove(w,xs):
    for b in w:
        b2,xs=pop(xs)
        if b!=b2: return None
    return xs
def strip_prefix(w,v):
    i=0
    while True:
        if i==len(w): return ((),v[i:])
        if i==len(v): return (w[i:],())
        if w[i]!=v[i]: return None
        i+=1
def remove_word(fuel,w,xs):
    if xs is None: return None
    if fuel==0: return remove(w,xs)
    if len(w)==0: return xs
    if not xs: return remove(w,[])
    v,nv=xs[0]; ys=xs[1:]
    if nv==0: return remove_word(fuel-1,w,ys)
    sp=strip_prefix(w,v)
    if sp is None: return None
    wr,vr=sp
    if not wr and not vr: return ys if nv==1 else [(v,nv-1)]+ys
    if not wr: return push(vr,1,ys) if nv==1 else cons1(vr,[(v,nv-1)]+ys)
    if not vr: return remove_word(fuel-1,wr,ys) if nv==1 else remove_word(fuel-1,wr,[(v,nv-1)]+ys)
    return None
def remove_fast(fuel,w,n,xs):
    if xs is None: return None
    if fuel==0: return xs if n==0 else None
    if n==0: return xs
    if not xs: return None
    x,nx=xs[0]; ys=xs[1:]
    sp=strip_prefix(w,x)
    if sp is None: return None
    wr,xr=sp
    if not wr and not xr:
        if nx<=n:
            return ys if nx==n else remove_fast(fuel-1,w,n-nx,ys)
        return [(x,nx-n)]+ys
    if not xr:   # wr nonempty
        if nx==1:
            if not ys: return None
            v,m=ys[0]; ys2=ys[1:]
            if v==wr+x:
                if not (m<=n): return cons1(x,[(v,m-n)]+ys2)
                if m==n: return push(x,1,ys2)
                if m+1==n: return remove_word(16,wr,ys2)
                if m+2==n: return remove_word(16,wr+w,ys2)
                return remove_fast(fuel-1,w,n-m,push(x,1,ys2))
            zs=remove_word(16,wr,ys)
            return None if zs is None else remove_fast(fuel-1,w,n-1,zs)
        zs=remove_word(16,w,xs)
        return None if zs is None else remove_fast(fuel-1,w,n-1,zs)
    if not wr:  # xr nonempty
        if nx==1: return remove_fast(fuel-1,w,n-1,push(xr,1,ys))
        if nx==0: return None
        return remove_fast(fuel-1,w,n-1,cons1(xr,[(x,nx-1)]+ys))
    return None
def zeros(xs): return all(all(b==0 for b in w) for w,_ in xs)
def remove_one(w,xs):
    if xs and xs[0][1]==1 and xs[0][0]==w: return xs[1:]
    return remove_word(16,w,xs)
def remove_exact(w,n,xs):
    if xs is None: return None
    if n==0: return xs
    if not xs: return None
    v,m=xs[0]; ys=xs[1:]
    if w==v:
        if not (m<=n): return [(v,m-n)]+ys
        if n==m: return ys
        return remove_fast(16,w,n-m,ys)
    if n==1: return remove_word(16,w,xs)
    return remove_fast(16,w,n,xs)
def qk(d,c):
    l,r,q,cd=c
    if d=='L' and cd=='R':
        b,r2=pop(r); return (push((b,),1,l),r2,q,'L')
    if d=='R' and cd=='L':
        b,l2=pop(l); return (l2,push((b,),1,r),q,'R')
    return c
def use_scan(s,n,c):
    q,d,sin,sout,ctx=SCANS[s]
    if c[2]!=q: return None
    zl,zr,_,_=qk(d,c)
    if d=='L':
        r2=remove_word(16,ctx,zr); l2=remove_fast(16,sin,n,zl)
        if r2 is None or l2 is None: return None
        r1=push(sout,n,r2)
        return (l2, r1 if not ctx else cons1(ctx,r1), q, d)
    else:
        l2=remove_word(16,ctx,zl); r2=remove_fast(16,sin,n,zr)
        if r2 is None or l2 is None: return None
        l1=push(sout,n,l2)
        return (l1 if not ctx else cons1(ctx,l1), r2, q, d)
def push_runs(xs,ys):
    for w,n in reversed(xs): ys=push(w,n,ys)
    return ys
def apply_macro(m,c):
    q1,d1,lin,rin,q2,d2,lout,rout=MACROS[m]
    if c[2]!=q1: return None
    zl,zr,_,_=qk(d1,c)
    l2=remove_word(16,lin,zl); r2=remove_word(16,rin,zr)
    if l2 is None or r2 is None: return None
    return (push_runs(lout,l2),push_runs(rout,r2),q2,d2)
# --- digit counters
def qF(p,t):
    per=qD(p); k,r=divmod(t,per)
    ph=p;u=g=s=0
    for _ in range(r):
        u+=take(ph);g+=qY(ph);s+=qo(ph);ph=QQ[ph]
    return (ph,k*qM(p)+u,k*qU(p)+g,k*qy(p)+s)
def qZ_open(t,xs):
    if not xs: return (0,[],t)
    if t==0: return (0,xs,0)
    p,n=xs[0]
    ph,u,g,s=qF(p,t)
    if not (u<=n): return None
    res=qZ_open(s,xs[1:])
    if res is None: return None
    e,ys,uo=res
    return (g,[(ph,n-u+e)]+ys,uo)
def qZ_open_many(ts,ta,ea,xs,ua):
    for t in ts:
        res=qZ_open(t,xs)
        if res is None: return None
        e,ys,uo=res; ta+=t;ea+=e;ua+=uo;xs=ys
    return (ta,ea,xs,ua)
def append_qK(xs,e2,ys2):
    if not xs: return ys2 if e2==0 else None
    if len(xs)==1: return [(xs[0][0],xs[0][1]+e2)]+ys2
    r=append_qK(xs[1:],e2,ys2)
    return None if r is None else [xs[0]]+r
def qZ_segs(segs):
    if not segs: return None
    ts,xs=segs[0]
    if len(segs)==1:
        r=qZ_open_many(ts,0,0,xs,0)
        if r is None: return None
        t,e,ys,u=r
        return (t,e,xs,ys) if u==0 else None
    r1=qZ_open_many(ts,0,0,xs,0); r2=qZ_segs(segs[1:])
    if r1 is None or r2 is None: return None
    t1,e1,ys1,u1=r1; t2,e2,xs2,ys2=r2
    if u1!=t2: return None
    ys=append_qK(ys1,e2,ys2)
    return None if ys is None else (t1,e1,xs+xs2,ys)
def qm(xs,r):
    for p,n in xs:
        r=remove_one(Q0[p],r)
        if r is None: return None
        r=remove_exact(W,n,r)
        if r is None: return None
    return r
def qL(xs,r):
    for p,n in reversed(xs):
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
    if l0 is None or r0 is None or not zeros(l0): return None
    res=step_many(txs,k,r0)
    if res is None: return None
    ke,rf=res
    return (zl,consN(W,ke,rf),3,'R')
def exec_cmd(cmd,c):
    t=cmd[0]
    if t=='m': return apply_macro(cmd[1],c)
    if t=='b': return qC_many(cmd[1],cmd[2],c)
    if t=='s': return use_scan(cmd[1],cmd[2],c)
    if t=='s2':
        for n1,n2 in cmd[3]:
            c=use_scan(cmd[1],n1,c)
            if c is None: return None
            c=use_scan(cmd[2],n2,c)
            if c is None: return None
        return c
    if t=='ms':
        for m,s,n in cmd[1]:
            c=apply_macro(m,c)
            if c is None: return None
            c=use_scan(s,n,c)
            if c is None: return None
        return c
    if t=='ms2':
        for m,n1,n2 in cmd[3]:
            c=apply_macro(m,c)
            if c is None: return None
            c=use_scan(cmd[1],n1,c)
            if c is None: return None
            c=use_scan(cmd[2],n2,c)
            if c is None: return None
        return c
    raise Exception(t)
def run_cmds(cmds,c):
    for i,cmd in enumerate(cmds):
        c2=exec_cmd(cmd,c)
        if c2 is None: return None,i
        c=c2
    return c,len(cmds)
def glider(c):
    if c[2]!=0: return False
    zl,zr,_,_=qk('L',c)
    a=remove_word(16,(O,O,I,O),zl); b=remove_word(16,(I,O,I,I,O,I,I,I,I,I,O,I,I,I,I,I,I,O),zr)
    return a is not None and b is not None and zeros(b)
# raw machine qi (mirror of the table), for checks
QI={(0,0):(1,1,'L'),(0,1):(4,1,'L'),(1,0):(2,1,'R'),(1,1):(1,1,'L'),(2,0):(0,1,'L'),(2,1):(3,0,'R'),
    (3,0):(2,1,'L'),(3,1):(1,0,'R'),(4,0):(5,0,'L'),(4,1):None,(5,0):(3,0,'R'),(5,1):(0,1,'L')}
def step(c):
    l,r,q,_=qk('R',c)
    b,r2=pop(r)
    tr=QI[(q,b)]
    if tr is None: return None
    q2,w,d=tr
    if d=='R': return (push((w,),1,l),r2,q2,'R')
    b2,l2=pop(l); return (l2,push((b2,),1,push((w,),1,r2)),q2,'R')
def norm(c):
    # canonical form: list of cells left (near first), right (head first), trimmed
    l,r,q,_=qk('R',c)
    def flat(xs):
        out=[]
        for w,n in xs: out.extend(list(w)*n)
        while out and out[-1]==0: out.pop()
        return tuple(out)
    return (flat(l),flat(r),q)
if __name__=="__main__":
    ok=0
    for k in range(46):
        c,i=run_cmds(CHUNKS[k],CFGS[k])
        good = c is not None and c==CFGS[k+1]
        if not good: print("chunk",k,"fails at cmd",i, c is None); 
        else: ok+=1
    print("chunks replayed:",ok,"/46; glider(cfg_46):",glider(CFGS[46]))

# --- fast exact versions (tables instead of the per-step loop); checked against qF/qZ_open
_QF_TAB={}
def _qf_tab(p):
    tab=_QF_TAB.get(p)
    if tab is None:
        tab=[]; ph=p;u=g=s=0
        for r in range(qD(p)):
            tab.append((ph,u,g,s)); u+=take(ph);g+=qY(ph);s+=qo(ph);ph=QQ[ph]
        tab=(tab,qD(p),qM(p),qU(p),qy(p)); _QF_TAB[p]=tab
    return tab
def qF_fast(p,t):
    tab,per,M,U,Y=_qf_tab(p); k,r=divmod(t,per); ph,u,g,s=tab[r]
    return (ph,k*M+u,k*U+g,k*Y+s)
def qZ_ok(t,xs):
    """True iff qZ_open(t,xs) is not None and its third component is 0."""
    for p,n in xs:
        if t==0: return True
        ph,u,g,s=qF_fast(p,t)
        if u>n: return False
        t=s
    return t==0
def qZ_open_fast(t,xs):
    steps=[]; i=0
    while i<len(xs) and t!=0:
        p,n=xs[i]; ph,u,g,s=qF_fast(p,t)
        if u>n: return None
        steps.append((ph,n-u,g)); t=s; i+=1
    if i==len(xs): e=0; ys=[]; uo=t
    else: e=0; ys=list(xs[i:]); uo=0
    # rebuild from the back: count of digit j gets the g of digit j+1
    out=[]
    for ph,nu,g in reversed(steps):
        out.append((ph,nu+e)); e=g
    out.reverse()
    return (e if steps else (0 if i==len(xs) else 0), out+ys, uo)

qZ_open_ref=qZ_open; qF_ref=qF
qZ_open=qZ_open_fast; qF=qF_fast
