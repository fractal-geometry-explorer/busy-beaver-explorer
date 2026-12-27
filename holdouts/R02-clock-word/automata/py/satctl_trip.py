"""Trip lemma by SAT: for every word w of a given regular language L (DFA reading from the far end), the trip
`plc Z> prc w` (head never left of the region's first cell) never halts, and when it comes back (state Y on the
region's first cell reading h) with j0 in front, the word behind j0 is again in L.  Exits (left of the region) and
wrong returns are allowed.  Unknowns: the right DFA R (from the far end, state 0 = blank, loops on 0), the left DFA
(from the region's first cell; state 0 = empty, no edge into it) and the set s of abstract configurations.
usage: satctl_trip.py MACHINE nL nR"""
import sys, time, json, itertools
import os as _os
sys.path.insert(0,_os.path.join(_os.path.dirname(_os.path.abspath(__file__)),'..','..','py'))
import clockx, clock
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from l1dfa import l1

def kdfa(d1,acc1,j0):
    """reading the right side from the far end: (L-state before the last <=len(j0) cells, those cells in reading
    order).  bad = the front is exactly j0 and the rest is not in L."""
    n=len(j0); S={}; Q=[]; delta=[]
    def sid(x):
        if x not in S: S[x]=len(Q); Q.append(x)
        return S[x]
    sid((0,()))
    i=0
    while i<len(Q):
        a,w=Q[i]; row=[]
        for b in (0,1):
            w2=w+(b,)
            if len(w2)>n: a2=d1[a][w2[0]]; w2=w2[1:]
            else: a2=a
            if a2==0 and w2==(0,)*len(w2) and len(w2)==n and False: pass
            row.append(sid((a2,w2)))
        delta.append(row); i+=1
    rj=tuple(reversed(j0))
    bad={i for i,(a,w) in enumerate(Q) if w==rj and a not in acc1}
    return delta,bad

def build(m,nL,nR,fixR=None):
    C=clock.Clock(m); T=C.T
    plc=list(C.plc); prc=list(C.prc); Z=C.Z; Y=C.Y; h=C.h; j0=list(C.jcells(C.B0))
    d1,acc1,_=l1(); dk,badk=kdfa(d1,acc1,j0)
    pool=IDPool(); cl=[]
    dL=lambda i,c,j: pool.id(('dL',i,c,j)); dR=lambda i,c,j: pool.id(('dR',i,c,j))
    s=lambda q,l,r: pool.id(('s',q,l,r))
    for (n,d) in ((nL,dL),(nR,dR)):
        for i in range(n):
            for c in (0,1):
                cl.append([d(i,c,j) for j in range(n)])
                for j in range(n):
                    for k in range(j+1,n): cl.append([-d(i,c,j),-d(i,c,k)])
    cl.append([dR(0,0,0)])
    if fixR is not None:
        for i in range(nR):
            for c in (0,1):
                for j in range(nR): cl.append([dR(i,c,j)] if fixR[i][c]==j else [-dR(i,c,j)])
    for i in range(nL):
        for c in (0,1): cl.append([-dL(i,c,0)])
    # product reachability with L and with K
    for name,dd in (('x',d1),('k',dk)):
        X=lambda a,r,name=name: pool.id((name,a,r))
        cl.append([X(0,0)])
        for a in range(len(dd)):
            for r in range(nR):
                for b in (0,1):
                    for r2 in range(nR):
                        cl.append([-X(a,r),-dR(r,b,r2),X(dd[a][b],r2)])
    # left start state after plc
    p=lambda k,i: pool.id(('p',k,i))
    cl.append([p(0,0)])
    for k in range(len(plc)):
        for i in range(nL):
            for j in range(nL): cl.append([-p(k,i),-dL(i,plc[k],j),p(k+1,j)])
    # right start state: word in L, then prc read (from its last cell to its first)
    rp=lambda k,r: pool.id(('rp',k,r))
    for a in acc1:
        for r in range(nR): cl.append([-pool.id(('x',a,r)),rp(0,r)])
    rprc=list(reversed(prc))
    for k in range(len(rprc)):
        for r in range(nR):
            for r2 in range(nR): cl.append([-rp(k,r),-dR(r,rprc[k],r2),rp(k+1,r2)])
    for l in range(nL):
        for r in range(nR): cl.append([-p(len(plc),l),-rp(len(rprc),r),s(Z,l,r)])
    # returns: no right string of state r may be "j0 then not L"
    for kk in badk:
        for r in range(nR): cl.append([-s(Y,0,r),-pool.id(('k',kk,r))])
    # steps
    for (q,b),tr in T.items():
        P=lambda l,rr: pool.id(('P',q,b,l,rr))
        for l in range(nL):
            if q==Y and l==0 and b==h: continue      # the return check: the trip ends here
            for r in range(nR):
                for rr in range(nR): cl.append([-s(q,l,r),-dR(rr,b,r),P(l,rr)])
        if tr is None:
            for l in range(nL):
                for rr in range(nR): cl.append([-P(l,rr)])
            continue
        w,dirn,q2=tr
        if dirn==1:
            for l in range(nL):
                for rr in range(nR):
                    for l2 in range(nL): cl.append([-P(l,rr),-dL(l,w,l2),s(q2,l2,rr)])
        else:
            Yv=lambda l,r2: pool.id(('Y',q,b,l,r2)); Zv=lambda lp,c,r2: pool.id(('Z',q,b,lp,c,r2))
            for l in range(1,nL):           # l = 0: the head leaves the region (an exit): nothing to check
                for rr in range(nR):
                    for r2 in range(nR): cl.append([-P(l,rr),-dR(rr,w,r2),Yv(l,r2)])
            for l in range(1,nL):
                for r2 in range(nR):
                    for lp in range(nL):
                        for c in (0,1): cl.append([-Yv(l,r2),-dL(lp,c,l),Zv(lp,c,r2)])
            for lp in range(nL):
                for c in (0,1):
                    for r2 in range(nR):
                        for r3 in range(nR): cl.append([-Zv(lp,c,r2),-dR(r2,c,r3),s(q2,lp,r3)])
    return pool,cl,(T,plc,prc,Z,Y,h,j0,d1,acc1,dk,badk)

if __name__=='__main__':
    m=sys.argv[1]; nL=int(sys.argv[2]); fixR=None
    if sys.argv[3].startswith('fix'):
        k=int(sys.argv[3][3:]); d1,acc1,_=l1(); S={}; Q=[]; D=[]
        def sid(x):
            if x not in S: S[x]=len(Q); Q.append(x)
            return S[x]
        sid((0,(0,)*k)); i=0
        while i<len(Q):
            a,w=Q[i]; D.append([sid((d1[a][b],(w+(b,))[-k:] if k else ())) for b in (0,1)]); i+=1
        fixR=D; nR=len(D)
    else: nR=int(sys.argv[3])
    t=time.time(); pool,cl,info=build(m,nL,nR,fixR)
    S=Cadical153(bootstrap_with=cl); ok=S.solve()
    print(m,nL,nR,'SAT' if ok else 'UNSAT',round(time.time()-t,1),'vars',pool.top,'clauses',len(cl),flush=True)
    if ok:
        mod=set(x for x in S.get_model() if x>0); g=lambda *a: pool.id(a) in mod
        DL=[[[j for j in range(nL) if g('dL',i,c,j)][0] for c in (0,1)] for i in range(nL)]
        DR=[[[j for j in range(nR) if g('dR',i,c,j)][0] for c in (0,1)] for i in range(nR)]
        print(json.dumps({'DL':DL,'DR':DR}))
