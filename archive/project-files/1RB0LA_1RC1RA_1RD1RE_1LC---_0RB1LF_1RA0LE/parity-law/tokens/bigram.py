# token-level bigram closure, efficient: loc=(head,l1,r1); step reads (l2,l1),(r1,r2)
import sys
sys.argv=sys.argv[:1]+sys.argv[1:3]+['2']+sys.argv[3:]
from ngram import cls, acfg, abs_step_raw, BOT, END
from macro import *
X=int(sys.argv[1]); MOD=int(sys.argv[2])
class BC:
    def __init__(s):
        s.LG=set(); s.RG=set(); s.pred={}; s.succ={}; s.loc=set(); s.fail=[]
    def addL(s,a,b):
        if (a,b) not in s.LG: s.LG.add((a,b)); s.pred.setdefault(b,set()).add(a); s.ch=True
    def addR(s,a,b):
        if (a,b) not in s.RG: s.RG.add((a,b)); s.succ.setdefault(a,set()).add(b); s.ch=True
    def seed(s,cfg):
        typ,L,c,g,R=acfg(cfg)
        Ls=[BOT]+L; Rs=R+[END]
        for a,b in zip(Ls,Ls[1:]): s.addL(a,b)
        for a,b in zip(Rs,Rs[1:]): s.addR(a,b)
        s.loc.add(((typ,c,g if typ=='D' else 0),Ls[-1],Rs[0]))
    def run(s,maxfail=10):
        rnd=0
        while True:
            rnd+=1; s.ch=False; n0=len(s.loc)
            for loc in list(s.loc):
                head,l1,r1=loc
                L2=[None] if l1==BOT else list(s.pred.get(l1,()))
                R2=[None] if r1==END else list(s.succ.get(r1,()))
                for l2 in L2:
                    Lw=(l1,) if l1==BOT else (l2,l1)
                    for r2 in R2:
                        Rw=(r1,) if r1==END else (r1,r2)
                        for r in abs_step_raw(head,Lw,Rw):
                            if r[0]!='OK':
                                s.fail.append((loc,Lw,Rw,r))
                                if len(s.fail)>=maxfail: return False
                                continue
                            _,h2,Ln,Rn=r
                            Ln=list(Ln); Rn=list(Rn)
                            # left bookkeeping
                            if Lw[0]==BOT: Ls=[BOT]+[t for t in Ln if t!=BOT]; far=[]
                            elif l2==BOT: Ls=[BOT]+Ln; far=[]
                            else: Ls=Ln; far=list(s.pred.get(l2,())) 
                            Rs=Rn+([END] if (Rw[-1]==END) else []); farR=[] if Rw[-1]==END else list(s.succ.get(r2,()))
                            for a,b in zip(Ls,Ls[1:]): s.addL(a,b)
                            for a,b in zip(Rs,Rs[1:]): s.addR(a,b)
                            # junction
                            if far:
                                if Ls:
                                    for l3 in far: s.addL(l3,Ls[0])
                                    nls=[Ls[-1]]
                                else: nls=far
                            else: nls=[Ls[-1]] if Ls else [BOT]
                            if farR:
                                if Rs:
                                    for r3 in farR: s.addR(Rs[-1],r3)
                                    nrs=[Rs[0]]
                                else: nrs=farR
                            else: nrs=[Rs[0]] if Rs else [END]
                            for a in nls:
                                for b in nrs: s.loc.add((h2,a,b))
            print('round',rnd,'locs',len(s.loc),'LG',len(s.LG),'RG',len(s.RG),'fails',len(s.fail),flush=True)
            if not s.ch and len(s.loc)==n0: return not s.fail
if __name__=='__main__':
    T0=int(sys.argv[4]); T1=int(sys.argv[5])
    B=BC()
    cells=[0]*200; h=100; tot=0
    cells,h,kind,k=run_to_next(cells,h,0); tot+=k
    ns=0
    while tot<T1:
        if tot>=T0: B.seed(from_tape(cells,h,kind)); ns+=1
        cells,h,kind,k=run_to_next(cells,h,3 if kind=='D' else 2); tot+=k
    print('seeded',ns,'locs',len(B.loc),'LG',len(B.LG),'RG',len(B.RG))
    ok=B.run()
    print('result',ok)
    for f in B.fail[:10]: print('FAIL',f)
