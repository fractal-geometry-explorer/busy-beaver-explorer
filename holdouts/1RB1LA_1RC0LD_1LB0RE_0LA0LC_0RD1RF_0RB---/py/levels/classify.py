"""Round patterns of the real run (README, "Every round of the run").

Runs the exact accelerated simulator (levelsim.py) and stops at every snapshot it reaches.  Each snapshot is split
into the wall side G (everything left of the first active D), the active defects, and the right end E.  A round is
run symbolically with tools/py/bbtools/symtm.py: the right end, then mid_lift through the active defects, then the
gadget on the wall side (the window: the part of G the head reads, found by growing it until the run does not reach
the unknown tape L on its left), then back.  The window and the end are generalised to symbolic runs `v + offset`
with the smallest offsets for which the symbolic run still goes through; a pattern found once covers every later
snapshot that matches it.  No Lean here: py/roundlib.py turns the patterns into Lean theorems.

usage: python3 classify.py MAXSTEPS WALLSECONDS OUT.json"""
import sys, time, collections, json
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../../tools/py'))
import levelsim as LS
from bbtools.symtm import Config, Ctx, Rep, Blank, Lin, run, STATES, TouchContext, NeedSplit, Halted
from bbtools.machine import Machine
M = Machine.parse("1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---")
DST, EST = STATES.index("D"), STATES.index("E")
DC = [0,1,1,0,1,1,0,1,0,1,0]
TI=(0,1,0)
CAP = 40
FAIL=(NeedSplit, TouchContext, Halted, RuntimeError, AssertionError)

def norm(g):
    it=[]
    for x in g:
        if x[0]=='U':
            for _ in range(x[2]): it += [('t',x[1]),('D',)]
        else: it.append(x)
    out=[]
    for x in it:
        if x[0]=='t':
            if out and out[-1][0]=='t': out[-1]=('t',out[-1][1]+x[1])
            else: out.append(x)
        else:
            if not out or out[-1][0]!='t': out.append(('t',0))
            out.append(x)
    if out[-1][0]!='t': out.append(('t',0))
    return out

def toks(items, spec=None, base=0):
    """spec: {index: offset} -> run i is v_(base+i) + offset; other runs exact."""
    out=[]
    for k,x in enumerate(items):
        if x[0]=='t':
            if spec is not None and k in spec: n=Lin('v%d'%(base+k))+spec[k]
            else: n=Lin(x[1])
            if not n.is_zero(): out.append(Rep((1,1,0), n))
        elif x[0]=='D': out += DC
        else: out.append(int(x[1]))
    return out

def split_two_ti(right):
    if not right or right[0]!=1: raise AssertionError("no carried 1")
    r=list(right[1:]); need=2
    while need:
        if not r: raise AssertionError("short")
        t=r.pop(0)
        if isinstance(t,Rep) and t.word==TI:
            if t.n.surely_ge(need):
                rest=t.n-need
                if not rest.is_zero(): r.insert(0,Rep(TI,rest))
                need=0
            else: raise AssertionError("tI count")
        elif isinstance(t,int):
            r.insert(0,t); cells=[r.pop(0) for _ in range(3)]
            if tuple(cells)!=TI: raise AssertionError("not tI")
            need-=1
        else: raise AssertionError("not tI")
    return r

def gadget(Gt):
    c=Config(Gt, DST, [1, Ctx("R")])
    fin=run(M, c, lambda c: (not c.steps.is_zero()) and c.right==[Ctx("R")], max_moves=50000)
    if fin.state!=DST or fin.left[-1]!=0: raise AssertionError("gadget end")
    return fin.left[:-1]

def dry_round(Gt, Et):
    """Gt: wall-side tokens (starting with Ctx L or Blank); Et: end tokens right of Mid. Returns list of events."""
    G=Gt; k=0
    cfg=Config([Ctx("Y0")]+Et, EST, [Blank()])
    ev=[]
    while True:
        cur="Y%d"%k
        stop=lambda c: (not c.steps.is_zero()) and (c.left==[Ctx(cur)] or (c.state==EST and c.right==[Blank()]))
        fin=run(M, cfg, stop, max_moves=50000)
        if fin.left!=[Ctx(cur)]:
            return ev, G, fin
        if fin.state!=DST: raise AssertionError("enter state")
        R1=split_two_ti(fin.right)
        G2=gadget(G); ev.append('g')
        G=G2+[Rep((1,1,0),Lin(2))]
        k+=1
        cfg=Config([Ctx("Y%d"%k),0], DST, R1)
        if k>6: raise AssertionError("too many sweeps")

def nod_round(Wt):
    c=Config(Wt, EST, [Blank()])
    return run(M, c, lambda c: (not c.steps.is_zero()) and c.state==EST and c.right==[Blank()], max_moves=50000)

def kinds(W): return tuple('t' if x[0]=='t' else (x[1] if x[0]=='c' else 'D') for x in W)

def structure(it):
    """-> ('mid', G items, mid runs, end items) or ('nod', items)"""
    # uniform region: D (t^w D)* with w>=2, right of every cell; then an end part
    xs=[i for i,x in enumerate(it) if x[0]!='t']
    cs=[i for i in xs if it[i][0]=='c']
    w=max(cs) if cs else -1
    ds=[i for i in xs if i>w]
    return w, ds

class Pat:
    def __init__(s, typ, gk, goff, gconc, anch, ek, eoff, econc, ndrop):
        s.typ, s.gk, s.goff, s.gconc, s.anch, s.ek, s.eoff, s.econc, s.ndrop = typ, gk, goff, gconc, anch, ek, eoff, econc, ndrop
        s.n=0; s.first=None
    def key(s): return (s.typ, s.gk, tuple(sorted(s.goff.items())), tuple(s.gconc), s.anch, s.ek, tuple(sorted(s.eoff.items())), tuple(s.econc))
    def okrun(s, items, off, conc):
        return all((items[i][1]>=off[i]) if i in off else (c is None or items[i][1]==c) for i,c in enumerate(conc))
    def match(s, G, E):
        k=len(s.gk)
        if k>len(G) or (s.anch and k!=len(G)): return False
        W=G[-k:]
        if kinds(W)!=s.gk or not s.okrun(W, s.goff, s.gconc): return False
        if s.typ=='mid':
            if kinds(E)!=s.ek or not s.okrun(E, s.eoff, s.econc): return False
        return True

def generalize(items, test, cand):
    off={}
    for i in cand:
        o2=dict(off); o2[i]=min(items[i][1],CAP)
        if test(o2): off=o2
    for i in list(off):
        lo,hi=0,off[i]
        while lo<hi:
            mid=(lo+hi)//2; o2=dict(off); o2[i]=mid
            if test(o2): hi=mid
            else: lo=mid+1
        off[i]=lo
    return off

pats=[]
stats=collections.Counter()
def classify(it, rnd, steps, cut=False):
    w, ds = structure(it)
    # choose: end part starts after the j-th D of ds (from the right) -- try j = last, last-1
    for ndrop in range(0, 3):
        if len(ds) < 1+ndrop:
            break
        first=ds[0]
        lastY = ds[len(ds)-1-ndrop]   # Y ends with this D
        G=it[:first]; E=it[lastY+1:]
        mid=[it[i+1][1] for i in ds[:len(ds)-1-ndrop]]
        if any(m<2 for m in mid): continue
        for p in pats:
            if p.typ=='mid' and p.ndrop==ndrop and p.match(G,E):
                p.n+=1; return p
        # new: find window
        k=1; ok=False
        while True:
            anch = k>=len(G) and not cut
            if k>=len(G) and cut: break
            W=G if anch else G[-k:]
            Gt=[Blank() if anch else Ctx("L")]+toks(W)
            try:
                dry_round(Gt, toks(E)); ok=True; break
            except TouchContext as e:
                if anch or str(e)!='L': break
                k+=2
            except FAIL: break
        if not ok: continue
        gc=[i for i,x in enumerate(W) if x[0]=='t' and x[1]>0]
        ec=[i for i,x in enumerate(E) if x[0]=='t' and x[1]>0]
        def tg(o):
            try: dry_round([Blank() if anch else Ctx("L")]+toks(W,o), toks(E)); return True
            except FAIL: return False
        goff=generalize(W, tg, gc)
        def te(o):
            try: dry_round([Blank() if anch else Ctx("L")]+toks(W,goff), toks(E,o,100)); return True
            except FAIL: return False
        eoff=generalize(E, te, ec)
        p=Pat('mid', kinds(W), goff, [x[1] if x[0]=='t' else None for x in W], anch, kinds(E), eoff, [x[1] if x[0]=='t' else None for x in E], ndrop)
        p.n=1; p.first=(rnd,steps); pats.append(p)
        print("new %d round %d %.3e mid ndrop=%d G %s %s E %s %s"%(len(pats),rnd,steps,ndrop," ".join(p.gk),goff," ".join(p.ek),eoff), flush=True)
        return p
    # nod: whole local round
    G=it
    for p in pats:
        if p.typ=='nod' and p.match(G,None): p.n+=1; return p
    k=1
    while True:
        anch=k>=len(G) and not cut
        if k>=len(G) and cut: print('cut too short', rnd); return None
        W=G if anch else G[-k:]
        try:
            nod_round([Blank() if anch else Ctx("L")]+toks(W)); break
        except TouchContext as e:
            if anch: print("nod fails", rnd, G[-12:]); return None
            k+=2
        except FAIL as e:
            print("nod fails", rnd, type(e), e, G[-12:]); return None
    gc=[i for i,x in enumerate(W) if x[0]=='t' and x[1]>0]
    def tg(o):
        try: nod_round([Blank() if anch else Ctx("L")]+toks(W,o)); return True
        except FAIL: return False
    goff=generalize(W, tg, gc)
    p=Pat('nod', kinds(W), goff, [x[1] if x[0]=='t' else None for x in W], anch, None, {}, [], 0)
    p.n=1; p.first=(rnd,steps); pats.append(p)
    print("new %d round %d %.3e nod G %s %s"%(len(pats),rnd,steps," ".join(p.gk),goff), flush=True)
    return p

def log(rnd, steps, g):
    # only the part of the tape near the wall and the end matters
    ci=[i for i,x in enumerate(g) if x[0]=='c']
    wi=ci[-1] if ci else 0
    lo=max(0, wi-30)
    for x in g[wi+1:]:
        if x[0]=='U' and x[1]<2: stats['smallU']+=1
    it=None
    if len(g)-wi >= 40:
        left=norm(g[lo:wi+6]); right=norm(g[-10:])
        xs=[i for i,x in enumerate(left) if x[0]=='c']
        w=xs[-1] if xs else -1
        dl=[i for i,x in enumerate(left) if i>w and x[0]=='D']
        rl=[i for i,x in enumerate(right) if x[0]=='D']
        if dl and len(rl)>=3 and dl[0]+1<len(left):
            it=left[:dl[0]+2]+[('D',)]+right[rl[-3]+1:]
    if it is None:
        it=norm(g[lo:])
    p=classify(it, rnd, steps, lo>0)
    stats['ok' if p else 'fail']+=1

if __name__=="__main__":
    t0=time.time()
    S,r,nj=LS.run(float(sys.argv[1]), log=log, wall=float(sys.argv[2]) if len(sys.argv)>2 else None)
    print("rounds",r,"steps %.3e"%S.steps,"time %.0f"%(time.time()-t0), dict(stats))
    for p in pats: print(p.n, p.first, p.typ, p.ndrop, " ".join(p.gk), p.goff, p.anch, p.ek and " ".join(p.ek), p.eoff)
    out=[{'typ':p.typ,'gk':list(p.gk),'goff':{str(k):v for k,v in p.goff.items()},'gconc':p.gconc,'anch':p.anch,
          'ek':list(p.ek) if p.ek else None,'eoff':{str(k):v for k,v in p.eoff.items()},'econc':p.econc,
          'ndrop':p.ndrop,'n':p.n,'first':list(p.first)} for p in pats]
    json.dump({'rounds': r, 'steps': S.steps, 'snapshots': stats['ok'], 'patterns': out},
              open(sys.argv[3], 'w'), indent=1)
