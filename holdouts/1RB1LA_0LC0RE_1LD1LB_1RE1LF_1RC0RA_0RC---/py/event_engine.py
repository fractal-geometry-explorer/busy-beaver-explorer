"""Event engine for the base-4 wall counter 1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC--- (sea of 100).
Plain sweeps (carry reaches only standard digits S0..S3 with run >= 1) are applied N at a time in closed form
(base-4 addition; a digit's run drops by one at each of its S1->S2 steps; steps = 20 + 8*last + sum over the
chain of (8*run + 10)).  Every other sweep (a carry reaching a run-0 digit, a non-standard wall, or the left end)
is one exact digits.py sweep, with the middle of a long carry chain of big-run S3 digits cut out."""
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
DG,S=_load(os.path.join(_HERE,'digits.py'),'m1')
PH={'S0':0,'S1':1,'S2':2,'S3':3}
WL=['S0','S1','S2','S3']
KEEP_TOP=3; KEEP_BOT=2; BIG=12

def next_bad(D):
    """sweeps until (and including) the first non-plain sweep."""
    n=len(D); best=None; pw=1; vlow=0
    for j in range(n):
        w,r=D[n-1-j]
        m1=pw-vlow
        if best is not None and m1>=best: break
        p=PH.get(w)
        if p is None:
            m=m1
            if best is None or m<best: best=m
            break
        if r==0: m=m1
        else: m=m1+(((1-p)%4)+4*(r-1)+1)*pw
        if best is None or m<best: best=m
        vlow+=p*pw; pw*=4
    else:
        m=pw-vlow     # carry off the top digit
        if best is None or m<best: best=m
    return best

def plain(D, L, N):
    """apply N plain sweeps in closed form; returns (L', steps). D modified in place."""
    n=len(D); pw=1; vlow=0; steps=20*N+8*N*L+4*N*(N-1)
    for j in range(n):
        i=n-1-j; w,r=D[i]
        A=(vlow+N)//pw
        if A==0: break
        p=PH[w]
        vlow+=p*pw; pw*=4
        hi=p+A-1
        c1=(hi-1)//4-(p-2)//4          # q = 1 mod 4 in [p, hi]
        shi=(hi-3)//4                    # q = 4s+3 in [p,hi], s = 0..shi
        if shi>=0:
            R=r+(p-2)//4; cnt=shi+1
            steps+=8*(R*cnt-shi*cnt//2)+10*cnt
        D[i]=(WL[(p+A)%4], r-c1)
        if r-c1<0: raise RuntimeError('negative run')
    return L+N, steps

def exact(D, L, end, check=False):
    """one digits.py sweep, cutting out stretches of big-run S3 digits from a long carry chain."""
    n=len(D); j=0
    while j<n and D[n-1-j][0]=='S3': j+=1
    c0=n-j                      # chain = D[c0:]
    keep=[False]*n
    for i in range(c0): keep[i]=True
    for i in range(c0, min(n, c0+KEEP_TOP)): keep[i]=True
    for i in range(max(c0, n-KEEP_BOT), n): keep[i]=True
    for i in range(c0, n):
        if D[i][1]<BIG:
            for t in range(max(c0,i-2), min(n,i+3)): keep[i]=True; keep[t]=True
    segs=[]; i=c0
    while i<n:
        if not keep[i]:
            k=i
            while k<n and not keep[k]: k+=1
            segs.append((i,k)); i=k
        else: i+=1
    if not segs:
        return S.sweep((False,D,L,end),carry=('S3',))
    Dt=[D[i] for i in range(n) if keep[i]]
    # per-digit cost of a cut S3 digit: insert one back (two run values) at the first cut place
    i0=segs[0][0]; pos0=sum(1 for i in range(i0) if keep[i]); r0=D[i0][1]
    c=[]
    for ins in ([],[('S3',r0)],[('S3',r0+1)]):
        rr=S.sweep((False,Dt[:pos0]+ins+Dt[pos0:],L,end),carry=('S3',))
        if rr[0]!='ok': return S.sweep((False,D,L,end),carry=('S3',))
        c.append(rr)
    a=c[2][2]-c[1][2]; b=c[1][2]-c[0][2]-a*r0
    res=c[0]
    ctx,nd,nl,ne=res[1]
    # the kept digits below the first KEEP_TOP chain digits must come back as S0 with the same runs
    lowk=[i for i in range(c0+KEEP_TOP, n) if keep[i]]
    want=[('S0',D[i][1]) for i in lowk]
    k=len(nd); pos=None
    for p in range(k-len(want), -1, -1):
        if nd[p:p+len(want)]==want: pos=p; break
    if pos is None: return S.sweep((False,D,L,end),carry=('S3',))
    out=nd[:pos]; q=0
    cutset={}
    for (u,v) in segs: cutset[u]=v
    i=c0+KEEP_TOP
    while i<n:
        if i in cutset:
            out+= [('S0',D[t][1]) for t in range(i,cutset[i])]; i=cutset[i]
        else:
            out.append(nd[pos+q]); q+=1; i+=1
    out+=nd[pos+q:]
    cost=sum(a*D[t][1]+b for (u,v) in segs for t in range(u,v))
    r=('ok',(ctx,out,nl,ne),res[2]+cost)
    if check:
        full=S.sweep((False,D,L,end),carry=('S3',))
        if full!=r:
            print('CUT MISMATCH'); print(D,L); print(r); print(full); raise SystemExit(5)
    return r
NB2=False
CW='S3'
