# token-level N-gram closure, loc=(head, Lw (N-1), Rw (N-1)); step reads the windows directly
import sys
X=int(sys.argv[1]); MOD=int(sys.argv[2]); N=int(sys.argv[3])
import ngram
ngram.X=X; ngram.MOD=MOD; ngram.N=N
if len(sys.argv)>6: ngram.KMOD=int(sys.argv[6])
from ngram import cls, acfg, abs_step_raw, BOT, END
from macro import *
class NC:
    def __init__(s):
        s.LG=set(); s.RG=set(); s.Lidx={}; s.Ridx={}; s.loc=set(); s.fail=[]; s.done=set()
    def addseq(s,seq,side,start=0):
        G=s.LG if side=='L' else s.RG
        for i in range(len(seq)-N+1):
            g=tuple(seq[i:i+N])
            if g not in G:
                G.add(g); s.ch=True
                if side=='L': s.Lidx.setdefault(g[1:],set()).add(g[0])
                else: s.Ridx.setdefault(g[:-1],set()).add(g[-1])
    def extL(s,w):
        # extend w (far->near) at far end by up to N-1 tokens (stop at BOT)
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
        s.loc.add(((typ,c,g if typ=='D' else 0),tuple(Ls[-(N-1):]),tuple(Rs[:N-1])))
    def run(s,maxfail=10):
        rnd=0
        while True:
            rnd+=1; s.ch=False; n0=len(s.loc)
            for loc in list(s.loc):
                head,Lw,Rw=loc
                res=abs_step_raw(head,Lw,Rw)
                for r in res:
                    if r[0]!='OK':
                        s.fail.append((loc,r))
                        if len(s.fail)>=maxfail: return False
                        continue
                    _,h2,Ln,Rn=r
                    Ln=[t for t in Ln if t!=BOT]; Rn=[t for t in Rn if t!=END]
                    lefts=[]
                    if Lw[0]==BOT: lefts=[(BOT,)+tuple(Ln)]
                    else:
                        for e in s.extL(Lw):
                            far=e[:len(e)-len(Lw)]
                            lefts.append(far+tuple(Ln))
                    rights=[]
                    if Rw[-1]==END: rights=[tuple(Rn)+(END,)]
                    else:
                        for e in s.extR(Rw):
                            far=e[len(Rw):]
                            rights.append(tuple(Rn)+far)
                    LW=set(); RW=set()
                    for q in lefts:
                        s.addseq(q,'L'); LW.add(q[-(N-1):])
                    for q in rights:
                        s.addseq(q,'R'); RW.add(q[:N-1])
                    for a in LW:
                        for b in RW: s.loc.add((h2,a,b))
            print('round',rnd,'locs',len(s.loc),'LG',len(s.LG),'RG',len(s.RG),'fails',len(s.fail),flush=True)
            if not s.ch and len(s.loc)==n0: return not s.fail
if __name__=='__main__':
    T0=int(sys.argv[4]); T1=int(sys.argv[5])
    B=NC()
    cells=[0]*200; h=100; tot=0
    cells,h,kind,k=run_to_next(cells,h,0); tot+=k
    ns=0
    while tot<T1:
        if tot>=T0: B.seed(from_tape(cells,h,kind)); ns+=1
        cells,h,kind,k=run_to_next(cells,h,3 if kind=='D' else 2); tot+=k
    print('seeded',ns,'locs',len(B.loc),'LG',len(B.LG),'RG',len(B.RG),flush=True)
    ok=B.run()
    print('result',ok)
    for f in B.fail[:10]: print('FAIL',f)
