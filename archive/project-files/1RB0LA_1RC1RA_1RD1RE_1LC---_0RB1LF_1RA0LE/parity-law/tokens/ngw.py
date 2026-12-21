# worklist version of the token-level N=3 closure
import sys, time, pickle, os
X=int(sys.argv[1]); MOD=int(sys.argv[2]); N=int(os.environ.get("NG","3"))
import ngram
ngram.X=X; ngram.MOD=MOD; ngram.N=N
KM=int(sys.argv[5]) if len(sys.argv)>5 else None
ngram.KMOD=KM
from ngram import cls, acfg, abs_step_raw, BOT, END
from macro import *
from collections import defaultdict
class W:
    def __init__(s):
        s.LG=set(); s.RG=set(); s.Lidx=defaultdict(set); s.Ridx=defaultdict(set)
        s.loc=set(); s.work=[]; s.inwork=set(); s.fail=[]
        s.byLw=defaultdict(set); s.byLpre=defaultdict(set); s.byRw=defaultdict(set); s.byRsuf=defaultdict(set)
    def dirty(s,l):
        if l not in s.inwork: s.inwork.add(l); s.work.append(l)
    def addL(s,g):
        if g in s.LG: return
        s.LG.add(g); s.Lidx[g[1:]].add(g[0])
        for l in list(s.byLw.get(g[1:],())): s.dirty(l)
        for j in range(1,N-1):
            for l in list(s.byLpre.get(g[N-j:],())): s.dirty(l)
    def addR(s,g):
        if g in s.RG: return
        s.RG.add(g); s.Ridx[g[:-1]].add(g[-1])
        for l in list(s.byRw.get(g[:-1],())): s.dirty(l)
        for j in range(1,N-1):
            for l in list(s.byRsuf.get(g[:j],())): s.dirty(l)
    def addseq(s,seq,side):
        for i in range(len(seq)-N+1):
            (s.addL if side=='L' else s.addR)(tuple(seq[i:i+N]))
    def addloc(s,l):
        if l in s.loc: return
        s.loc.add(l); h,Lw,Rw=l
        s.byLw[Lw].add(l); s.byRw[Rw].add(l)
        for j in range(1,N-1):
            s.byLpre[Lw[:j]].add(l); s.byRsuf[Rw[-j:]].add(l)
        s.dirty(l)
    def extL(s,w):
        res=[tuple(w)]
        for _ in range(N-1):
            nxt=[]
            for x in res:
                if x[0]==BOT: nxt.append(x); continue
                for a in s.Lidx.get(x[:N-1],()): nxt.append((a,)+x)
            res=nxt
        return res
    def extR(s,w):
        res=[tuple(w)]
        for _ in range(N-1):
            nxt=[]
            for x in res:
                if x[-1]==END: nxt.append(x); continue
                for a in s.Ridx.get(x[-(N-1):],()): nxt.append(x+(a,))
            res=nxt
        return res
    def seed(s,cfg):
        typ,L,c,g,R=acfg(cfg)
        Ls=[BOT]+L; Rs=R+[END]
        s.addseq(Ls,'L'); s.addseq(Rs,'R')
        s.addloc(((typ,c,g if typ=='D' else 0),tuple(Ls[-(N-1):]),tuple(Rs[:N-1])))
    def process(s,loc):
        head,Lw,Rw=loc
        for r in abs_step_raw(head,Lw,Rw):
            if r[0]!='OK':
                s.fail.append((loc,r)); continue
            _,h2,Ln,Rn=r
            Ln=[t for t in Ln if t!=BOT]; Rn=[t for t in Rn if t!=END]
            lefts=[(BOT,)+tuple(Ln)] if Lw[0]==BOT else [e[:len(e)-len(Lw)]+tuple(Ln) for e in s.extL(Lw)]
            rights=[tuple(Rn)+(END,)] if Rw[-1]==END else [tuple(Rn)+e[len(Rw):] for e in s.extR(Rw)]
            LW=set(); RW=set()
            for q in lefts:
                s.addseq(q,'L'); LW.add(q[-(N-1):])
            for q in rights:
                s.addseq(q,'R'); RW.add(q[:N-1])
            for a in LW:
                for b in RW: s.addloc((h2,a,b))
    def run(s,maxfail=10,report=60):
        t0=time.time(); last=t0; n=0
        while s.work:
            l=s.work.pop(); s.inwork.discard(l)
            s.process(l); n+=1
            if len(s.fail)>=maxfail: return False
            if time.time()-last>report:
                last=time.time()
                print('t=%d processed %d work %d locs %d LG %d RG %d fails %d'%(last-t0,n,len(s.work),len(s.loc),len(s.LG),len(s.RG),len(s.fail)),flush=True)
        print('done processed',n,'locs',len(s.loc),'LG',len(s.LG),'RG',len(s.RG),'fails',len(s.fail))
        return not s.fail
if __name__=='__main__':
    T0=int(sys.argv[3]); T1=int(sys.argv[4])
    B=W()
    cells=[0]*200; h=100; tot=0
    cells,h,kind,k=run_to_next(cells,h,0); tot+=k
    while tot<T1:
        if tot>=T0: B.seed(from_tape(cells,h,kind))
        cells,h,kind,k=run_to_next(cells,h,3 if kind=='D' else 2); tot+=k
    print('seeded locs',len(B.loc),'LG',len(B.LG),'RG',len(B.RG),flush=True)
    ok=B.run()
    print('result',ok)
    for f in B.fail[:10]: print('FAIL',f)
    if ok:
        pickle.dump((B.LG,B.RG,B.loc),open('closure_%s_%s_%s.pkl'%(X,MOD,KM),'wb'))
