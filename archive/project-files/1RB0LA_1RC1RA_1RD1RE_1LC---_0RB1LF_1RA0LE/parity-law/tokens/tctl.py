# token-level CTL with growing DFAs whose states are sigma(prefix) computed incrementally
import sys, os, time
X=int(os.environ.get('TX','4')); MOD=4; KM=2
CAP=int(os.environ.get('TM','3'))      # irregular-count cap
HIST=int(os.environ.get('TH','1'))   # tokens of history in state
import ngram
ngram.X=X; ngram.MOD=MOD; ngram.KMOD=KM; ngram.N=3
from ngram import cls, clsk, acfg, abs_step_raw, BOT, END
from macro import *
from collections import defaultdict
def odd(c):
    return (isinstance(c,int) and c%2==1) or (isinstance(c,tuple) and c[1]%2==1)
def irrR(t):
    k,z=t
    if z is None: return True
    gen_k = (k==3) or (isinstance(k,tuple) and k[1]==1)
    gen_z = (z==2) or (isinstance(z,tuple) and z[1]==2)
    return not (gen_k and gen_z)
def irrL(b):
    return not (b==2 or (isinstance(b,tuple) and b[1]==2))
MODE=os.environ.get('TMODE','since')
def stepR(q,t):
    cnt,hist=q
    if MODE=='since': cnt=0 if irrR(t) else min(cnt+1,CAP)
    else: cnt=min(cnt+irrR(t),CAP)
    return (cnt, (hist+(t,))[-HIST:] if HIST else ())
def stepL(q,t):
    cnt,hist=q
    if MODE=='since': cnt=0 if irrL(t) else min(cnt+1,CAP)
    else: cnt=min(cnt+irrL(t),CAP)
    return (cnt, (hist+(t,))[-HIST:] if HIST else ())
Q0=('start',)
class T:
    def __init__(s):
        s.dL=defaultdict(dict); s.dR=defaultdict(dict)   # q -> tok -> q'
        s.pL=defaultdict(set); s.pR=defaultdict(set)     # q' -> {(q,tok)}
        s.cfg=set(); s.work=[]; s.fail=[]; s.par={}
        s.depL=defaultdict(set); s.depR=defaultdict(set)
    def addL(s,q,t):
        q2=stepL((0,()) if q==Q0 else q,t)
        if t not in s.dL[q]:
            s.dL[q][t]=q2; s.pL[q2].add((q,t))
            for c in list(s.depL.get(q2,())): s.push(c)
        return q2
    def addR(s,q,t):
        q2=stepR((0,()) if q==Q0 else q,t)
        if t not in s.dR[q]:
            s.dR[q][t]=q2; s.pR[q2].add((q,t))
            for c in list(s.depR.get(q2,())): s.push(c)
        return q2
    def push(s,c):
        s.work.append(c)
    def add_cfg(s,c,par=None):
        if c in s.cfg: return
        s.cfg.add(c); s.par[c]=par; s.work.append(c)
        h,qL,qR=c
        s.depL[qL].add(c); s.depR[qR].add(c)
        for (q1,t1) in list(s.pL.get(qL,())): s.depL[q1].add(c)
        for (q1,t1) in list(s.pR.get(qR,())): s.depR[q1].add(c)
    def seed(s,cfg):
        typ,L,c,g,R=acfg(cfg)
        q=Q0
        for b in L: q=s.addL(q,b)
        qL=q; q=Q0
        for t in reversed(R): q=s.addR(q,t)
        s.add_cfg(((typ,c,g if typ=='D' else 0),qL,q))
    def popsL(s,qL):
        out=[]
        if qL==Q0: return [((BOT,),Q0)]
        for (q1,t1) in s.pL[qL]:
            if q1==Q0: out.append(((BOT,t1),Q0)); continue
            for (q2,t2) in s.pL[q1]: out.append(((t2,t1),q2))
        return out
    def popsR(s,qR):
        if qR==Q0: return [((END,),Q0)]
        out=[]
        for (q1,t1) in s.pR[qR]:
            if q1==Q0: out.append(((t1,END),Q0)); continue
            for (q2,t2) in s.pR[q1]: out.append(((t1,t2),q2))
        return out
    def process(s,c):
        head,qL,qR=c
        for Lw,qLb in s.popsL(qL):
            for Rw,qRb in s.popsR(qR):
                for r in abs_step_raw(head,Lw,Rw):
                    if r[0]!='OK':
                        s.fail.append((c,Lw,Rw,r)); continue
                    _,h2,Ln,Rn=r
                    q=qLb
                    for b in Ln:
                        if b==BOT: continue
                        q=s.addL(q,b)
                    q2=qRb
                    for t in reversed(Rn):
                        if t==END: continue
                        q2=s.addR(q2,t)
                    s.add_cfg((h2,q,q2),c)
    def run(s,maxfail=5,limit=2000000):
        t0=time.time(); last=t0; n=0
        while s.work:
            c=s.work.pop(); s.process(c); n+=1
            if len(s.fail)>=maxfail: return False
            if time.time()-last>30:
                last=time.time(); print('t=%d n=%d work=%d cfg=%d dL=%d dR=%d'%(last-t0,n,len(s.work),len(s.cfg),sum(len(v) for v in s.dL.values()),sum(len(v) for v in s.dR.values())),flush=True)
            if len(s.cfg)>limit: print('limit'); return None
        print('closed: cfg',len(s.cfg),'dL',sum(len(v) for v in s.dL.values()),'dR',sum(len(v) for v in s.dR.values()))
        return not s.fail
    def trace(s,c,n=12):
        out=[]
        while c is not None and len(out)<n: out.append(c); c=s.par.get(c)
        return out[::-1]
if __name__=='__main__':
    T0=int(sys.argv[1]); T1=int(sys.argv[2])
    B=T()
    cells=[0]*200; h=100; tot=0
    cells,h,kind,k=run_to_next(cells,h,0); tot+=k
    while tot<T1:
        if tot>=T0: B.seed(from_tape(cells,h,kind))
        cells,h,kind,k=run_to_next(cells,h,3 if kind=='D' else 2); tot+=k
    print('seeded cfg',len(B.cfg),flush=True)
    ok=B.run()
    print('result',ok)
    for f in B.fail[:3]:
        print('FAIL',f[1:])
        for x in B.trace(f[0]): print('   ',x)
