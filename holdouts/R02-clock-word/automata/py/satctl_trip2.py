"""Trip lemma by SAT, with labelled cells.  For every word w of the language L (DFA from the far end), the trip
`plc Z> prc w` (head never left of the region's first cell) never halts, and a return (state Y on the region's
first cell reading h, j0 in front) leaves a word in L.  Right of the head: the unvisited word cells (u, tracked
exactly by L's DFA) and, nearer the head, visited cells (v, tracked by an unknown DFA F, state 0 = none yet, no edge
into it).  Left of the head (all visited): an unknown DFA from the region's first cell (state 0 = empty, no edge
into it).  usage: satctl_trip2.py MACHINE LANG nL nF"""
import sys, time, json
import os as _os
sys.path.insert(0,_os.path.join(_os.path.dirname(_os.path.abspath(__file__)),'..','..','py'))
import clockx, clock, langs
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from satctl_trip import kdfa

def build(m,lang,nL,nF):
    C=clock.Clock(m); T=C.T
    plc=list(C.plc); prc=list(C.prc); Z=C.Z; Y=C.Y; h=C.h; j0=list(C.jcells(C.B0))
    d1,acc1,_,dead=langs.LANGS[lang](); nA=len(d1)
    dk,badk=kdfa(d1,acc1,j0); nK=len(dk)
    pool=IDPool(); cl=[]
    dL=lambda i,c,j: pool.id(('dL',i,c,j)); dF=lambda i,c,j: pool.id(('dF',i,c,j))
    s=lambda q,l,a,f: pool.id(('s',q,l,a,f))
    for (n,d) in ((nL,dL),(nF,dF)):
        for i in range(n):
            for c in (0,1):
                cl.append([d(i,c,j) for j in range(1,n)])
                cl.append([-d(i,c,0)])
                for j in range(n):
                    for k in range(j+1,n): cl.append([-d(i,c,j),-d(i,c,k)])
    upred={}   # (a,b) -> [a'] with d1[a'][b]==a
    for a2 in range(nA):
        for b in (0,1): upred.setdefault((d1[a2][b],b),[]).append(a2)
    # x(k,a,f): some right string (u cells then v cells) reaches K-state k and R-state (a,f)
    X=lambda k,a,f: pool.id(('x',k,a,f))
    cl.append([X(0,0,0)])
    for k in range(nK):
        for a in range(nA):
            for b in (0,1):
                cl.append([-X(k,a,0),X(dk[k][b],d1[a][b],0)])
                for f in range(nF):
                    for f2 in range(1,nF): cl.append([-X(k,a,f),-dF(f,b,f2),X(dk[k][b],a,f2)])
    for kk in badk:
        for a in range(nA):
            for f in range(nF): cl.append([-s(Y,0,a,f),-X(kk,a,f)])
    # start
    p=lambda k,i: pool.id(('p',k,i))
    cl.append([p(0,0)])
    for k in range(len(plc)):
        for i in range(nL):
            for j in range(1,nL): cl.append([-p(k,i),-dL(i,plc[k],j),p(k+1,j)])
    rq=lambda k,f: pool.id(('rq',k,f))
    cl.append([rq(0,0)]); rprc=list(reversed(prc))
    for k in range(len(rprc)):
        for f in range(nF):
            for f2 in range(1,nF): cl.append([-rq(k,f),-dF(f,rprc[k],f2),rq(k+1,f2)])
    for a in acc1:
        for l in range(nL):
            for f in range(nF): cl.append([-p(len(plc),l),-rq(len(rprc),f),s(Z,l,a,f)])
    # steps.  head letter: u (only when f == 0) or v.
    for (q,b),tr in T.items():
        Pv=lambda l,a,f: pool.id(('P',q,b,l,a,f))
        for l in range(nL):
            if q==Y and l==0 and b==h: continue
            for a in range(nA):
                # u head cell: state (a,0) has predecessor (a',0) with d1[a'][b]==a
                for a2 in upred.get((a,b),[]): cl.append([-s(q,l,a,0),Pv(l,a2,0)])
                for f in range(1,nF):
                    for f2 in range(nF): cl.append([-s(q,l,a,f),-dF(f2,b,f),Pv(l,a,f2)])
        if tr is None:
            for l in range(nL):
                for a in range(nA):
                    for f in range(nF): cl.append([-Pv(l,a,f)])
            continue
        w,dirn,q2=tr
        if dirn==1:
            for l in range(nL):
                for a in range(nA):
                    for f in range(nF):
                        for l2 in range(1,nL): cl.append([-Pv(l,a,f),-dL(l,w,l2),s(q2,l2,a,f)])
        else:
            Yv=lambda l,a,f: pool.id(('Y',q,b,l,a,f))
            for l in range(1,nL):
                for a in range(nA):
                    for f in range(nF):
                        for f2 in range(1,nF): cl.append([-Pv(l,a,f),-dF(f,w,f2),Yv(l,a,f2)])
            for l in range(1,nL):
                for a in range(nA):
                    for f in range(1,nF):
                        for lp in range(nL):
                            for c in (0,1):
                                for f3 in range(1,nF):
                                    cl.append([-Yv(l,a,f),-dL(lp,c,l),-dF(f,c,f3),s(q2,lp,a,f3)])
    return pool,cl

if __name__=='__main__':
    m,lang=sys.argv[1],sys.argv[2]; nL=int(sys.argv[3]); nF=int(sys.argv[4])
    t=time.time(); pool,cl=build(m,lang,nL,nF)
    S=Cadical153(bootstrap_with=cl); ok=S.solve()
    print(m,lang,nL,nF,'SAT' if ok else 'UNSAT',round(time.time()-t,1),'vars',pool.top,'clauses',len(cl),flush=True)
    if ok:
        mod=set(x for x in S.get_model() if x>0); g=lambda *a: pool.id(a) in mod
        DL=[[[j for j in range(nL) if g('dL',i,c,j)][0] for c in (0,1)] for i in range(nL)]
        DF=[[[j for j in range(nF) if g('dF',i,c,j)][0] for c in (0,1)] for i in range(nF)]
        print(json.dumps({'DL':DL,'DF':DF}))
