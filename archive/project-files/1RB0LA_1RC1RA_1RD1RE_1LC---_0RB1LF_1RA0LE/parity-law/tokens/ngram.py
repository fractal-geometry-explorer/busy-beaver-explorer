# token-level n-gram closure (CPS-style) for the macro model; abstraction: exact <= X, else class mod MOD
import sys
from macro import *
from rules import local_rule
X=int(sys.argv[1]) if len(sys.argv)>1 else 8
MOD=int(sys.argv[2]) if len(sys.argv)>2 else 8
N=int(sys.argv[3]) if len(sys.argv)>3 else 3   # window of N-1 tokens kept at each side, N-grams recorded
def cls(v):
    if v is None: return None
    return v if v<=X else ('B',v%MOD)
KMOD=None
def clsk(v):
    if KMOD is None: return cls(v)
    if v is None: return None
    return v if v<=X else ('K',v%KMOD)
def reps(c):
    if isinstance(c,tuple) and c[0]=='K':
        r=c[1]; v=X+1
        while v%KMOD!=r: v+=1
        return [v,v+KMOD,v+2*KMOD,v+3*KMOD]
    if c is None: return [None]
    if isinstance(c,int): return [c]
    r=c[1]; v=X+1
    while v%MOD!=r: v+=1
    return [v,v+MOD]
def acfg(cfg):
    typ,L,c,g,R=cfg
    return typ,[cls(b) for b in L],cls(c),cls(g),[(clsk(k),cls(z)) for k,z in R]
BOT='BOT'; END='END'
from itertools import product
cache={}
def abs_step_raw(head,Lw,Rw):
    """head=(typ,c,g) abstract; Lw tuple far->near (may start with BOT); Rw tuple near->far (may end with END).
    returns list of results: ('HALT',) / ('BAD',..) / ('OK',head',Lnew(list abs, replaces Lw's tokens), Rnew)"""
    key=(head,Lw,Rw)
    if key in cache: return cache[key]
    typ,c,g=head
    blankL = len(Lw)>0 and Lw[0]==BOT
    Ltok=[t for t in Lw if t!=BOT]
    endR = len(Rw)>0 and Rw[-1]==END
    Rtok=[t for t in Rw if t!=END]
    if Rtok and Rtok[-1][1] is None: endR=True
    out=set()
    choicesL=[reps(t) for t in Ltok]
    choicesR=[[(a,b) for a in reps(k) for b in reps(z)] for (k,z) in Rtok]
    combos=0
    # limit combinatorics: use first rep for all, then vary each token separately
    base=( [ch[0] for ch in choicesL], [ch[0] for ch in choicesR] )
    variants=[base]
    for i,ch in enumerate(choicesL):
        for v in ch[1:]:
            l=list(base[0]); l[i]=v; variants.append((l,base[1]))
    for i,ch in enumerate(choicesR):
        for v in ch[1:]:
            r=list(base[1]); r[i]=v; variants.append((base[0],r))
    for cc in reps(c):
        for gg in (reps(g) if typ=='D' else [0]):
            for (Lc,Rc) in variants:
                if endR and Rc: 
                    Rc=list(Rc)
                    if Rc[-1][1] is not None: continue
                res=local_rule(typ,cc,gg,Lc,Rc,blankL=blankL,endR=endR)
                if res[0]=='OK':
                    _,t2,c2,g2,Ln,Rn,k=res
                    out.add(('OK',(t2,cls(c2),cls(g2) if t2=='D' else 0),tuple(cls(b) for b in Ln),tuple((clsk(a),cls(b)) for a,b in Rn)))
                else:
                    out.add(tuple(map(str,res)))
    cache[key]=list(out)
    return cache[key]

def grams(seq,n):
    return [tuple(seq[i:i+n]) for i in range(len(seq)-n+1)]
def abs_step(head,Lx,Rx):
    """compose: try near 2 tokens each side, widen on NEEDL/NEEDR"""
    for m in (2,3,4):
        Lw=Lx[-m:] if len(Lx)>m else Lx
        Rw=Rx[:m] if len(Rx)>m else Rx
        res=abs_step_raw(head,tuple(Lw),tuple(Rw))
        if any(r[0] in ('NEEDL','NEEDR') for r in res) and (len(Lx)>m or len(Rx)>m): continue
        out=[]
        for r in res:
            if r[0]!='OK': out.append(r); continue
            _,h2,Ln,Rn=r
            farL=Lx[:len(Lx)-len(Lw)]; farR=Rx[len(Rw):]
            if Lw and Lw[0]==BOT: Ln=Ln  # BOT handled by caller
            out.append(('OK',h2,tuple(farL)+tuple(Ln),tuple(Rn)+tuple(farR)))
        return out
    return [('NEED',)]

class Closure:
    def __init__(self):
        self.LG=set(); self.RG=set(); self.LGi={}; self.RGi={}; self.loc={}; self.fail=[]; self.done=set()
    def add_side(self,seq,side):
        G=self.LG if side=='L' else self.RG
        for g in grams(seq,N):
            if g not in G:
                G.add(g); self.changed=True
                if side=='L': self.LGi.setdefault(g[1:],[]).append(g)
                else: self.RGi.setdefault(g[:-1],[]).append(g)
    def seed(self,cfg):
        typ,L,c,g,R=acfg(cfg)
        Ls=[BOT]+L; Rs=R+[END]
        self.changed=False
        self.add_side(Ls,'L'); self.add_side(Rs,'R')
        self.loc[((typ,c,g if typ=='D' else 0),tuple(Ls[-(N-1):]),tuple(Rs[:N-1]))]=None
    def extL(self,seq,need):
        out=[]; stack=[tuple(seq)]
        while stack:
            s=stack.pop()
            if len(s)>=need or s[0]==BOT: out.append(s); continue
            pre=s[:N-1]
            for g in self.LGi.get(pre,()): stack.append((g[0],)+s)
        return out
    def extR(self,seq,need):
        out=[]; stack=[tuple(seq)]
        while stack:
            s=stack.pop()
            if len(s)>=need or s[-1]==END: out.append(s); continue
            suf=s[-(N-1):]
            for g in self.RGi.get(suf,()): stack.append(s+(g[-1],))
        return out
    def run(self,limit=100000,maxfail=10):
        rnd=0
        while True:
            rnd+=1; self.changed=False; nloc=len(self.loc)
            for loc in list(self.loc):
                head,Lw,Rw=loc
                for Lx in self.extL(Lw,N+1):
                    for Rx in self.extR(Rw,N+1):
                        key=(head,Lx,Rx)
                        if key in self.done: continue
                        self.done.add(key)
                        for r in abs_step(head,Lx,Rx):
                            if r[0]!='OK':
                                self.fail.append((loc,Lx,Rx,r))
                                if len([f for f in self.fail if f[3][0]!='NEEDR'])>=maxfail: return False
                                continue
                            _,h2,Ln,Rn=r
                            Ls=[t for t in Ln if t!=BOT]; Rs=[t for t in Rn if t!=END]
                            Ls=([BOT] if Lx[0]==BOT else [])+Ls
                            Rs=Rs+([END] if Rx[-1]==END else [])
                            if len(Ls)<N-1 and Ls[:1]!=[BOT]: self.fail.append((loc,Lx,Rx,('SHORTL',))); continue
                            if len(Rs)<N-1 and Rs[-1:]!=[END]: self.fail.append((loc,Lx,Rx,('SHORTR',))); continue
                            self.add_side(Ls,'L'); self.add_side(Rs,'R')
                            nl=(h2,tuple(Ls[-(N-1):]),tuple(Rs[:N-1]))
                            if nl not in self.loc: self.loc[nl]=key
            print('round',rnd,'locs',len(self.loc),'LG',len(self.LG),'RG',len(self.RG),'fails',len(self.fail),flush=True)
            if not self.changed and len(self.loc)==nloc: return not self.fail
            if len(self.loc)>limit: return None
if __name__=='__main__':
    T0=int(sys.argv[4]) if len(sys.argv)>4 else 10**6
    cells=[0]*200; h=100; st=0; tot=0
    cells,h,kind,k=run_to_next(cells,h,0); tot+=k
    while tot<T0:
        cells,h,kind,k=run_to_next(cells,h,3 if kind=='D' else 2); tot+=k
    cfg=from_tape(cells,h,kind)
    print('seed at',tot,acfg(cfg)[0:4])
    C=Closure(); C.seed(cfg)
    ok=C.run()
    print('result',ok)
    for f in C.fail[:5]: print('FAIL',f)
