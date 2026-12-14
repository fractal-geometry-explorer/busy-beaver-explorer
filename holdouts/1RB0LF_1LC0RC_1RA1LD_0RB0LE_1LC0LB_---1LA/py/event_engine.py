"""Event engine for the base-4 wall counter 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA (sea of 110).
Plain sweeps (a carry reaching only standard digits W0..W3 whose run is at least 4) are applied N at a time in
closed form: base-4 addition; a digit's run changes by -1, -2, 0, +3 at its own steps 0->1, 1->2, 2->3, 3->0 and by
-2 at its left neighbour's steps 1->2 and 3->0; the last run grows by 2 per sweep and loses 2 at the bottom digit's
steps 1->2 and 3->0; steps of one sweep = 11*last + (65 if the stop is W1 else 37) + sum over the chain of
(11*run + 50).  Every other sweep is one exact digits.py sweep, with stretches of big-run W3 digits cut out of a long
carry chain (their cost and result read off two extra symbolic sweeps)."""
import sys
import os, importlib.util
_HERE=os.path.dirname(os.path.abspath(__file__))
def _load(path, which):
    spec=importlib.util.spec_from_file_location('digits_'+which, path)
    DG=importlib.util.module_from_spec(spec); spec.loader.exec_module(DG)
    S=DG.SPEC
    if which=='m1' and 'U' not in S.shapes:   # the two walls macro4.py adds for this machine (16 November run)
        S.shapes['U']=[(2,3)]; S.shapes['V']=[(3,1)]
        S.order=sorted(S.shapes.items(), key=lambda kv:-len(kv[1]))
    return DG,S
DG,S=_load(os.path.join(_HERE,'digits.py'),'m2')
PH={'W0':0,'W1':1,'W2':2,'W3':3}
WL=['W0','W1','W2','W3']
CW='W3'; ZW='W0'; CUTD=1; VSTEP=2
KEEP_TOP=3; KEEP_BOT=2; BIG=12
RMIN=4      # an arrival at a digit with run < RMIN is done exactly
LMIN=8
OWN=[-1,-2,0,3]

def first_low(r, p, py):
    """index t (1-based) of the first arrival at which the run (before it) is < RMIN; py None: left neighbour
    not standard (then only until x's first 3->0, after which the left neighbour is reached: return that t+1
    at most)."""
    t=1; run=r; q=p; qy=py
    if py is not None and r>RMIN+24:
        c=(r-RMIN-24)//4
        t+=16*c; run-=4*c
    for _ in range(200):
        if run<RMIN: return t
        ph=q%4
        run+=OWN[ph]
        if ph==3:
            if qy is None: return t+1
            if qy%2==1: run-=2
            qy+=1
        q+=1; t+=1
    raise RuntimeError('first_low did not settle')

def next_bad(D, L):
    if L<LMIN: return 1
    n=len(D); best=None; pw=1; vlow=0
    for j in range(n):
        i=n-1-j
        w,r=D[i]
        m1=pw-vlow
        if best is not None and m1>=best: break
        p=PH.get(w)
        if p is None:
            if best is None or m1<best: best=m1
            break
        py=PH.get(D[i-1][0]) if i>=1 else None
        t=first_low(r,p,py)
        m=m1+(t-1)*pw
        if best is None or m<best: best=m
        vlow+=p*pw; pw*=4
    else:
        m=pw-vlow
        if best is None or m<best: best=m
    return best

def cnt(lo, hi, a):
    """#q in [lo,hi] with q = a mod 4"""
    if hi<lo: return 0
    return (hi-a)//4-(lo-1-a)//4

def F(M):
    return (M//2)*((M//2)-1)+(M%2)*(M//2) if M>0 else 0

def plain(D, L, N):
    n=len(D); pw=1; vlow=0
    A=[0]*n
    for j in range(n):
        i=n-1-j
        a=(vlow+N)//pw
        if a==0: break
        A[i]=a
        vlow+=PH[D[i][0]]*pw; pw*=4
    steps=37*N
    tr=[None]*n
    for i in range(n):
        if A[i]:
            p=PH[D[i][0]]; hi=p+A[i]-1
            tr[i]=[cnt(p,hi,k) for k in range(4)]   # c01 c12 c23 c30 (by phase before)
    # last run
    p0=PH[D[-1][0]]
    i0=0 if p0%2==1 else 1
    Ssum=0
    if N-2-i0>=0:
        Sx=(N-2-i0)//2
        Ssum=(Sx+1)*(N-1-i0)-Sx*(Sx+1)
    steps+=11*(N*L+N*(N-1)-2*Ssum)
    newD=list(D)
    for i in range(n):
        if not A[i]: continue
        p=PH[D[i][0]]; r=D[i][1]; c=tr[i]
        steps+=28*c[1]
        n3=c[3]
        if n3:
            py=PH[D[i-1][0]]
            op=sum(OWN[q] for q in range(p,3))
            # sum over s<n3 of 11*(r+op-2*(floor((py+s)/2)-floor(py/2)))+50
            sfl=F(py+n3)-F(py)
            steps+=11*(n3*(r+op)-2*(sfl-n3*(py//2)))+50*n3
        own=-c[0]-2*c[1]+3*c[3]
        take=0
        if i>=1 and A[i-1]:
            take=2*(tr[i-1][1]+tr[i-1][3])
        nr=r+own-take
        if nr<0: raise RuntimeError('negative run')
        newD[i]=(WL[(p+A[i])%4], nr)
    b=tr[-1]
    nL=L+2*N-2*(b[1]+b[3])
    D[:]=newD
    return nL, steps

def exact(D, L, end, check=False):
    """one digits.py sweep, cutting out stretches of big-run carry digits from a long carry chain; what a cut digit
    becomes (wall and run shift) and costs is read off two extra symbolic sweeps with one such digit put back."""
    n=len(D); j=0
    while j<n and D[n-1-j][0]==CW: j+=1
    c0=n-j
    keep=[False]*n
    for i in range(c0): keep[i]=True
    for i in range(c0, min(n, c0+KEEP_TOP)): keep[i]=True
    for i in range(max(c0, n-KEEP_BOT), n): keep[i]=True
    for i in range(c0, n):
        if D[i][1]<BIG:
            for t in range(max(c0,i-2), min(n,i+3)): keep[t]=True
    segs=[]; i=c0
    while i<n:
        if not keep[i]:
            k=i
            while k<n and not keep[k]: k+=1
            segs.append((i,k)); i=k
        else: i+=1
    full=lambda: S.sweep((False,D,L,end),carry=(CW,))
    if not segs: return full()
    kidx=[i for i in range(n) if keep[i]]
    Dt=[D[i] for i in kidx]
    i0=segs[0][0]; pos0=sum(1 for i in range(i0) if keep[i]); r0=D[i0][1]
    c=[]
    for ins in ([],[(CW,r0)],[(CW,r0+VSTEP)]):
        rr=S.sweep((False,Dt[:pos0]+ins+Dt[pos0:],L,end),carry=(CW,))
        if rr[0]!='ok': return full()
        c.append(rr)
    R0,R1,R2=c[0][1][1],c[1][1][1],c[2][1][1]
    if len(R1)!=len(R0)+1 or len(R2)!=len(R1): return full()
    q=0
    while q<len(R0) and R0[q]==R1[q]: q+=1
    if R1[q+1:]!=R0[q:] or R2[:q]!=R0[:q] or R2[q+1:]!=R0[q:]: return full()
    w1,x1=R1[q]; w2,x2=R2[q]
    if w1!=w2 or x2-x1!=VSTEP: return full()
    off=x1-r0
    a=(c[2][2]-c[1][2])//VSTEP; b=c[1][2]-c[0][2]-a*r0
    # Dt index pos0 (the kept digit after the first cut) sits at R0 index q; later kept chain digits follow one to one
    out=list(R0[:q]); t=pos0
    cutat={u:v for u,v in segs}
    i=i0
    while i<n:
        if i in cutat:
            out+=[(w1,D[u][1]+off) for u in range(i,cutat[i])]; i=cutat[i]
        else:
            out.append(R0[q+t-pos0]); t+=1; i+=1
    out+=R0[q+t-pos0:]
    cost=sum(a*D[u][1]+b for (s0,s1) in segs for u in range(s0,s1))
    r=('ok',(c[0][1][0],out,c[0][1][2],c[0][1][3]),c[0][2]+cost)
    if check:
        f=full()
        if f!=r:
            print('CUT MISMATCH'); print(D,L); print(r); print(f); raise SystemExit(5)
    return r
NB2=True
