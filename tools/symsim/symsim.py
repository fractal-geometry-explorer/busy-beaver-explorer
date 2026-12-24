# symsim: a symbolic simulator for tapes made of periodic blocks.
#   tape  = list of segments: ['L', str] (literal cells) or ['B', word, exponent]; the head is inside a literal.
#   exponents are linear expressions (Lin) in named parameters with lower bounds, or INF for the blank ends.
#   * base steps run the machine inside the literal; walking off it unrolls one copy from the neighbouring block
#     (which needs exponent >= 1: for a parameter this raises its lower bound, i.e. it is recorded as a condition).
#   * block crossing: if between two unroll requests at the same block the head's literal only gained a prefix E
#     (state and literal otherwise the same, nothing unrolled from the other side), each further copy does the same,
#     so all remaining copies are crossed at once, leaving the block E^n behind.
#   * loops: at every unroll request the shape (state, literals, block words, head place) is recorded; when a shape
#     comes back with the exponents shifted, the stretch in between is re-run with fresh parameters for the exponents;
#     if it closes up for all values above recorded bounds it is a proved rule and is applied as often as the bounds allow.
# Everything is exact: a result is a statement about the machine for all parameter values above the printed bounds.
import sys,itertools
def parse(M):
    """'1RB1RE_0LC...' -> {(state, bit): (write, move, next) or None}"""
    T={}
    for st,row in enumerate(M.split('_')):
        for b in (0,1):
            t=row[3*b:3*b+3]
            T[(st,b)]=None if '-' in t else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
    return T
INF=float('inf')
import os
RADII=tuple(int(x) for x in os.environ.get('RADII','1,2,3').split(','))
class Lin:
    __slots__=('c','k')
    def __init__(s,k=0,c=None): s.k=k; s.c=dict(c) if c else {}
    def __add__(s,o):
        o=lin(o); c=dict(s.c)
        for v,a in o.c.items():
            c[v]=c.get(v,0)+a
            if c[v]==0: del c[v]
        return Lin(s.k+o.k,c)
    __radd__=__add__
    def __neg__(s): return Lin(-s.k,{v:-a for v,a in s.c.items()})
    def __sub__(s,o): return s+(-lin(o))
    def __rsub__(s,o): return lin(o)-s
    def __mul__(s,n): return Lin(s.k*n,{v:a*n for v,a in s.c.items() if a*n})
    __rmul__=__mul__
    def isconst(s): return not s.c
    def __eq__(s,o): o=lin(o); return s.k==o.k and s.c==o.c
    def __hash__(s): return hash((s.k,tuple(sorted(s.c.items()))))
    def __repr__(s):
        t=[('%s'%v if a==1 else '%d%s'%(a,v)) for v,a in sorted(s.c.items())]
        if s.k or not t: t.append(str(s.k))
        return '+'.join(t).replace('+-','-')
    def subst(s,env):
        r=Lin(s.k)
        for v,a in s.c.items(): r=r+ (lin(env[v])*a if v in env else Lin(0,{v:a}))
        return r
def lin(x): return x if isinstance(x,Lin) else Lin(x)
class Fail(Exception): pass
class Halt(Exception): pass
class Sim:
    def __init__(s,T,segs,si,off,state,lb=None,rules=None,depth=0,pmax=40):
        s.T=T; s.segs=segs; s.si=si; s.off=off; s.st=state; s.lb=dict(lb or {}); s.rules=rules if rules is not None else {}
        s.depth=depth; s.pmax=pmax; s.seen={}; s.ncheck=0; s.events={'L':Lin(0),'R':Lin(0)}; s.lastreq=None; s.unroll_other=0
        s.fresh=itertools.count(); s.log=[]; s.wit=None; s.ub={}; s.cons=[]; s.start=None; s.sublog=[]; s.radii=RADII; s.maxdepth=3; s.submax=2*10**5; s.subchecks=400; s.napplied=0; s.clog=None; s.jsteps=0; s.failed=set(); s.infinite=None; s.steps=0; s.auto_raise=True; s.use_loops=True
    # ---- bounds
    def minval(s,e):
        if e is INF: return INF
        e=lin(e); m=e.k
        for v,a in e.c.items():
            if a<0:
                if v not in s.ub: return -INF
                m+=a*s.ub[v]
            else: m+=a*s.lb.get(v,0)
        return m
    def maxval(s,e):
        e=lin(e); m=e.k
        for v,a in e.c.items():
            if a>0:
                if v not in s.ub: return INF
                m+=a*s.ub[v]
            else: m+=a*s.lb.get(v,0)
        return m
    def wval(s,e): return lin(e).subst(s.wit).k
    def substitute(s,env,why=''):
        """replace unknowns everywhere (v -> Lin)"""
        def f(e): return e if e is INF else lin(e).subst(env)
        for segs in (s.segs,s.start or []):
            for g in segs:
                if g[0]=='B': g[2]=f(g[2])
        for k in s.events: s.events[k]=f(s.events[k])
        s.cons=[(e,m) for e,m in ((f(e),m) for e,m in s.cons) if e.c]
        if s.jsteps is not None: s.jsteps=f(s.jsteps)
        for v,x in env.items(): s.sublog.append('%s = %r%s'%(v,x,why)); s.lb.pop(v,None); s.ub.pop(v,None); s.wit.pop(v,None)
    def assume_ge(s,e,m):
        """record e >= m (known true for the witness)"""
        e=lin(e)
        if s.minval(e)>=m: return
        if len(e.c)==1:
            (v,a),=e.c.items()
            if a>0: s.lb[v]=max(s.lb.get(v,0),-((e.k-m)//a))
            else:
                u=(e.k-m)//(-a); s.ub[v]=min(s.ub.get(v,u),u)
            if v in s.ub and s.lb.get(v,0)==s.ub[v]: s.substitute({v:Lin(s.ub[v])},'  (pinned)')
        elif e.c: s.cons.append((e,m))
    def need_ge(s,e,m):
        """is e >= m? Without a witness: true if it follows from the bounds, else the bound of a single unknown is
        raised (generic run). With a witness: decided by the witness, and the decision is recorded as a condition."""
        if s.minval(e)>=m: return True
        e=lin(e)
        if e.isconst(): return False
        if s.maxval(e)<m: return False
        if s.wit is None:
            if s.auto_raise and len(e.c)==1:
                (v,a),=e.c.items()
                if a>0:
                    s.lb[v]=max(s.lb.get(v,0),-((e.k-m)//a)); return True
            raise Fail('cannot decide %r >= %d'%(e,m))
        if s.wval(e)>=m: s.assume_ge(e,m); return True
        s.assume_ge(-e,1-m); return False
    def set_zero(s,e):
        """e == 0 is known: solve for one unknown and substitute"""
        e=lin(e)
        if e.isconst():
            if e.k: raise Fail('inconsistent')
            return
        for v in sorted(e.c,reverse=True):
            a=e.c[v]
            if abs(a)==1:
                rest=Lin(e.k,{u:c for u,c in e.c.items() if u!=v})
                s.substitute({v:(rest*(-1) if a==1 else rest)},'  (a block ran out)'); return
        raise Fail('cannot solve %r = 0'%e)
    def floordiv(s,e,q):
        """floor(e/q) as a linear expression; unknowns are re-parametrised by residue (from the witness) when needed"""
        e=lin(e)
        while True:
            bad=[v for v,a in e.c.items() if a%q]
            if not bad: return Lin(e.k//q,{v:a//q for v,a in e.c.items()})
            if s.wit is None: raise Fail('residue of %r mod %d unknown'%(e,q))
            v=bad[0]; import math
            qq=q//math.gcd(e.c[v],q); r=s.wit[v]%qq; nv=v+"'"
            w=(s.wit[v]-r)//qq; lbv=s.lb.get(v,0); ubv=s.ub.get(v)
            s.substitute({v:Lin(r,{nv:qq})},'  (residue class)')
            s.wit[nv]=w; s.lb[nv]=max(0,-((r-lbv)//qq))
            if ubv is not None: s.ub[nv]=(ubv-r)//qq
            e=e.subst({v:Lin(r,{nv:qq})})
    # ---- tape helpers
    def unroll(s,side):
        """head has walked off its literal on the given side (-1 left, +1 right); bring in cells"""
        i=s.si+side
        if i<0 or i>=len(s.segs): raise Fail('ran off the described tape')
        g=s.segs[i]
        if g[0]=='L':
            if side>0: s.segs[s.si][1]+=g[1]
            else: s.off+=len(g[1]); s.segs[s.si][1]=g[1]+s.segs[s.si][1]; s.si-=1
            del s.segs[i]; return
        w,e=g[1],g[2]
        if e is not INF:
            if lin(e).isconst() and lin(e).k<=0:
                del s.segs[i]
                if side<0: s.si-=1
                return s.unroll(side)
            if not s.need_ge(e,1):
                if s.wit is None: raise Fail('block may be empty')
                s.set_zero(lin(g[2]))
                # the block is gone; segments may have been renumbered only by this deletion
                i=s.segs.index(g); del s.segs[i]
                if side<0: s.si-=1
                return s.unroll(side)
            e=g[2]
            g[2]=lin(e)-1
            if lin(g[2]).isconst() and g[2].k==0:
                del s.segs[i]
                if side<0: s.si-=1
        if side>0: s.segs[s.si][1]+=w
        else: s.off+=len(w); s.segs[s.si][1]=w+s.segs[s.si][1]
        if e is INF: s.events['L' if side<0 else 'R']=s.events['L' if side<0 else 'R']+len(w)
    def shape(s):
        out=[s.st,s.si,s.off]
        for g in s.segs: out.append(('L',g[1]) if g[0]=='L' else ('B',g[1],g[2] is INF))
        return tuple(out)
    def exps(s): return [g[2] for g in s.segs if g[0]=='B' and g[2] is not INF]
    def setexps(s,ex):
        it=iter(ex)
        for g in s.segs:
            if g[0]=='B' and g[2] is not INF: g[2]=next(it)
    def copysegs(s): return [list(g) for g in s.segs]
    def compress(s):
        """absorb whole copies next to blocks, turn long repetitions in the head literal into blocks, merge equal blocks"""
        changed=True
        while changed:
            changed=False
            for i in range(max(0,s.si-3),min(len(s.segs),s.si+4)):
                g=s.segs[i]
                if g[0]!='B': continue
                w=g[1]
                # absorb copies from the literal on the right (not touching the head cell) and on the left
                if i+1<len(s.segs) and s.segs[i+1][0]=='L':
                    r=s.segs[i+1]
                    while r[1].startswith(w) and not (i+1==s.si and s.off<len(w)):
                        r[1]=r[1][len(w):]; g[2]=g[2] if g[2] is INF else lin(g[2])+1
                        if i+1==s.si: s.off-=len(w)
                        changed=True
                if i>0 and s.segs[i-1][0]=='L':
                    l=s.segs[i-1]
                    while l[1].endswith(w) and not (i-1==s.si and s.off>=len(l[1])-len(w)):
                        l[1]=l[1][:-len(w)]; g[2]=g[2] if g[2] is INF else lin(g[2])+1; changed=True
                # merge with an equal block
                if i+1<len(s.segs) and s.segs[i+1][0]=='B' and s.segs[i+1][1]==w:
                    b=s.segs[i+1]; g[2]=INF if (g[2] is INF or b[2] is INF) else lin(g[2])+lin(b[2]); del s.segs[i+1]
                    if s.si>i+1: s.si-=1
                    changed=True; break
            # drop empty literals between blocks (keep the head's)
            for i in range(max(0,s.si-3),min(len(s.segs),s.si+4)):
                g=s.segs[i]
                if g[0]=='L' and g[1]=='' and i!=s.si:
                    del s.segs[i]
                    if s.si>i: s.si-=1
                    changed=True; break
        # new blocks from repetitions inside the head literal, left of the head and right of the head
        lit=s.segs[s.si][1]
        for isleft,(lo,hi) in enumerate(((max(s.off+1,0),len(lit)),(0,min(max(s.off,0),len(lit))))):
            seg=lit[lo:hi]; best=None
            if len(seg)<12: continue
            for p in range(1,min(s.pmax,len(seg)//3)+1):
                i=p; L=len(seg)
                while i<L:
                    if seg[i]!=seg[i-p]: i+=1; continue
                    j=i
                    while j<L and seg[j]==seg[j-p]: j+=1
                    tot=j-(i-p); n=tot//p
                    if n>=3 and tot>=12 and (best is None or n*p>best[1]*best[2]): best=(i-p,p,n)
                    i=j+1
                if best: break
            if best:
                st,p,n=best; w=seg[st:st+p]
                a=lit[:lo+st]; b=lit[lo+st+n*p:]
                if isleft:   # left of head: a | block | b(with head)
                    s.segs[s.si:s.si+1]=[['L',a],['B',w,Lin(n)],['L',b]]; s.off-=len(a)+n*p; s.si+=2
                else:
                    s.segs[s.si:s.si+1]=[['L',a],['B',w,Lin(n)],['L',b]]
                return s.compress()
    def show(s,maxlit=60):
        out=[]
        for i,g in enumerate(s.segs):
            if g[0]=='L':
                t=g[1]
                if i==s.si:
                    o=max(0,min(len(t),s.off)); t=t[:o]+('<' if s.off<0 else '')+'['+'ABCDEF'[s.st]+']'+('>' if s.off>=len(t) else '')+t[o:]
                if len(t)>maxlit: t=t[:maxlit//2]+'..'+t[-maxlit//2:]
                out.append(t)
            else: out.append('(%s)^%s'%(g[1],'inf' if g[2] is INF else g[2]))
        return ' '.join(out)
    # ---- running
    def run(s,maxsteps=10**7,stop=None,maxchecks=10**9):
        """runs until stop(sim, side) is true at an unroll request, a halt, the limits, or a proved infinite loop"""
        T=s.T; n=0
        while n<maxsteps:
            lit=s.segs[s.si][1]
            if 0<=s.off<len(lit):
                # fast inner loop inside the literal
                cells=list(lit); off=s.off; st=s.st; L=len(cells)
                while 0<=off<L and n<maxsteps:
                    tr=T[(st,int(cells[off]))]
                    if tr is None: s.segs[s.si][1]=''.join(cells); s.off=off; s.st=st; s.steps+=n; raise Halt()
                    cells[off]=str(tr[0]); off+=tr[1]; st=tr[2]; n+=1
                s.segs[s.si][1]=''.join(cells); s.off=off; s.st=st
                continue
            side=-1 if s.off<0 else 1
            # ---- an unroll request: checkpoint
            s.ncheck+=1
            if stop and stop(s,side): s.steps+=n; return 'stop'
            if s.ncheck>maxchecks: s.steps+=n; return 'checks'
            nb=s.segs[s.si+side] if 0<=s.si+side<len(s.segs) else None
            if nb is None: s.steps+=n; return 'edge'
            if nb[0]=='B':
                # block crossing?
                key=(side,s.st,nb[1])
                lit=s.segs[s.si][1]
                if getattr(s,'CROSS',True) and s.lastreq and s.lastreq[0]==key and s.lastreq[3]==s.unroll_other:
                    X=s.lastreq[1]
                    ok= lit.endswith(X) if side>0 else lit.startswith(X)
                    if ok and len(lit)>len(X):
                        E=lit[:len(lit)-len(X)] if side>0 else lit[len(X):]
                        e=nb[2]
                        if e is INF:
                            s.infinite='crosses the blank tape forever (emitting %s per %s)'%(E,nb[1]); s.steps+=n; return 'infinite'
                        # all remaining copies: e cycles
                        if s.jsteps is not None: s.jsteps=s.jsteps+lin(e)*(n-s.lastreq[2])
                        if s.clog is not None: s.clog.append((side,'ABCDEF'[s.st],nb[1],e,E,X))
                        newb=['B',E,lin(e)+1]
                        if side>0:
                            s.segs[s.si:s.si+2]=[newb,['L',X]]; s.si+=1; s.off=len(X)
                        else:
                            s.segs[s.si-1:s.si+1]=[['L',X],newb]; s.si-=1; s.off=-1
                        s.lastreq=None; s.unroll_other=0
                        continue
                s.compress()
                nb=s.segs[s.si+side] if 0<=s.si+side<len(s.segs) else None
                if nb is not None and nb[0]=='B':
                    s.lastreq=((side,s.st,nb[1]),s.segs[s.si][1],n,0); s.unroll_other=0
                else: s.lastreq=None
                # ---- loops
                if s.use_loops:
                    r=s.loopcheck(side)
                    if r=='infinite': s.steps+=n; return 'infinite'
                    if r=='applied': s.lastreq=None; continue
            else: s.lastreq=None
            if s.lastreq is None or s.lastreq[0][0]!=side: pass
            # count unrolls from the side other than the last request's block
            before=len(s.segs)
            s.unroll(side)
            if s.lastreq and s.lastreq[0][0]!=side: s.unroll_other+=1
        s.steps+=n
        return 'steps'
    def compress_local(s): s.compress()
    def wshape(s,R,side):
        lo=max(0,s.si-R); hi=min(len(s.segs),s.si+R+1)
        out=[s.st,side,s.si-lo]
        for g in s.segs[lo:hi]: out.append(('L',g[1]) if g[0]=='L' else ('B',g[1],g[2] is INF))
        return tuple(out),lo,hi
    def loopcheck(s,side):
        """local loops: for windows of R segments around the head, a window shape that keeps coming back is re-run
        on its own with fresh parameters for the exponents; if it returns to itself the result is a rule that holds
        in any context, and it is applied as often as its bounds allow."""
        for R in s.radii:
            sh,lo,hi=s.wshape(R,side)
            cnt=s.seen.get(sh,0)+1; s.seen[sh]=cnt
            if cnt<2: continue
            if sh not in s.rules:
                s.rules[sh]=None
                if s.depth>=s.maxdepth: continue
                win=[list(g) for g in s.segs[lo:hi]]
                names=[]
                for g in win:
                    if g[0]=='B' and g[2] is not INF:
                        v='x%d_%d'%(s.depth,next(s.fresh)); names.append(v); g[2]=Lin(0,{v:1})
                sub=Sim(s.T,win,s.si-lo,s.off,s.st,lb={},rules=s.rules,depth=s.depth+1,pmax=s.pmax)
                sub.radii=s.radii; sub.maxdepth=s.maxdepth
                full0=sub.shape(); first=[True]; hit=[False]
                def stop(sim,sd):
                    if first[0]: first[0]=False; return False
                    if sd!=side: return False
                    sim.compress()
                    if sim.shape()==full0: hit[0]=True; return True
                    return False
                try: sub.run(maxsteps=s.submax,stop=stop,maxchecks=s.subchecks)
                except (Fail,Halt): continue
                if not hit[0]: continue
                ee=sub.exps()
                if len(ee)!=len(names): continue
                d=[]
                for v,e in zip(names,ee):
                    df=lin(e)-Lin(0,{v:1})
                    if not df.isconst(): d=None; break
                    d.append(df.k)
                if d is None: continue
                if any(not sub.events[k].isconst() for k in sub.events): continue
                st=None if sub.jsteps is None else lin(sub.jsteps)+sub.steps
                s.rules[sh]=dict(d=d,lb=[sub.lb.get(v,0) for v in names],ev={k:v.k for k,v in sub.events.items()},names=names,steps=st)
                s.log.append('rule (R=%d): %s exps %s from %s'%(R,sub.show(30),d,s.rules[sh]['lb']))
            rule=s.rules[sh]
            if rule is None: continue
            idx=[i for i in range(lo,hi) if s.segs[i][0]=='B' and s.segs[i][2] is not INF]
            ex=[lin(s.segs[i][2]) for i in idx]
            d=rule['d']; L=rule['lb']
            if len(ex)!=len(d): continue
            cands=[]; ok=True
            if s.wit is None:
                for e,dd,l in zip(ex,d,L):
                    if dd<0:
                        if e.isconst(): cands.append(Lin((e.k-l)//(-dd)+1) if e.k>=l else Lin(0))
                        elif dd==-1: cands.append(e-l+1)
                        elif all(a%(-dd)==0 for a in e.c.values()):
                            if s.minval(e)<l: ok=False
                            else: cands.append(s.floordiv(e-l,-dd)+1)
                        else: ok=False
                    elif s.minval(e)<l: ok=False
                if not ok: continue
            else:
                # decide applicability with the witness first, without recording anything
                for e,dd,l in zip(ex,d,L):
                    if s.wval(e)<l: ok=False
                if not ok: continue
                for i,dd,l in zip(idx,d,L):
                    e=lin(s.segs[i][2])
                    s.need_ge(e,l)
                    if dd<0:
                        e=lin(s.segs[i][2])
                        c=s.floordiv(e-l,-dd)+1
                        cands.append(c)
                ex=[lin(s.segs[i][2]) for i in idx]
                cands=[c.subst({}) for c in cands]
            if not cands:
                s.infinite='a proved loop with no shrinking exponent: %s per round; window %s'%(d,sh); return 'infinite'
            if s.wit is None:
                nmin=cands[0]; bad=False
                for c in cands[1:]:
                    df=c-nmin
                    if not df.isconst(): bad=True; break
                    if df.k<0: nmin=c
                if bad: raise Fail('cannot order loop counts %r'%(cands,))
                if nmin.isconst():
                    if nmin.k<=0: continue
                elif s.minval(nmin)<1: continue
            else:
                # re-evaluate candidates after possible re-parametrisation
                cands=[]
                for i,dd,l in zip(idx,d,L):
                    if dd<0: cands.append(s.floordiv(lin(s.segs[i][2])-l,-dd)+1)
                nmin=min(cands,key=lambda c:s.wval(c))
                for c in cands:
                    if not (c-nmin).isconst(): s.assume_ge(c-nmin,0)
                # substitutions by pinning may have changed things: recompute
                cands=[]
                for i,dd,l in zip(idx,d,L):
                    if dd<0: cands.append(s.floordiv(lin(s.segs[i][2])-l,-dd)+1)
                nmin=min(cands,key=lambda c:s.wval(c))
                ex=[lin(s.segs[i][2]) for i in idx]
                if s.wval(nmin)<1: continue
            if s.jsteps is not None and rule['steps'] is not None and nmin.isconst() and all(e.isconst() for e in ex):
                f=rule['steps'].subst({v:e for v,e in zip(rule['names'],ex)})
                l=rule['steps'].subst({v:e+(nmin.k-1)*dd for v,e,dd in zip(rule['names'],ex,d)})
                s.jsteps=lin(s.jsteps)+Lin((f.k+l.k)*nmin.k//2)
            else: s.jsteps=None
            for i,e,dd in zip(idx,ex,d): s.segs[i][2]=e+nmin*dd
            for k in s.events: s.events[k]=s.events[k]+nmin*rule['ev'][k]
            if s.clog is not None: s.clog.append(('loop',R,nmin,tuple(d)))
            s.napplied+=1
            i=0
            while i<len(s.segs):
                g=s.segs[i]
                if g[0]=='B' and g[2] is not INF and lin(g[2]).isconst() and lin(g[2]).k==0:
                    del s.segs[i]
                    if s.si>i: s.si-=1
                    continue
                i+=1
            i=0
            while i+1<len(s.segs):
                if s.segs[i][0]=='L' and s.segs[i+1][0]=='L':
                    if s.si==i+1: s.off+=len(s.segs[i][1]); s.si=i
                    s.segs[i][1]+=s.segs[i+1][1]; del s.segs[i+1]
                    if s.si>i+1: s.si-=1
                    continue
                i+=1
            return 'applied'
        return None
def blank_sim(M,**kw):
    T=parse(M)
    return Sim(T,[['B','0',INF],['L','0'],['B','0',INF]],1,0,0,**kw)
if __name__=='__main__':
    M=sys.argv[1]; N=int(float(sys.argv[2])) if len(sys.argv)>2 else 10**6
    s=blank_sim(M)
    try: r=s.run(maxsteps=N)
    except Halt: r='HALT'
    print(r,s.steps,'base steps;',s.ncheck,'requests; edge cells',s.events)
    print(s.show())
    for l in s.log[:40]: print('  ',l)
