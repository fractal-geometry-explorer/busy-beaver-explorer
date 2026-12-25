#!/usr/bin/env python3
"""stack_closure: one pass of 1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA from tapes with any number of blocks. It does NOT close.

cut_closure.py keeps the whole tape in a shape, so it needs a fixed number of blocks. Here a shape holds only the counted
blocks nearest to the head (--left, --right); what lies behind them is chopped into segments with one counted block each and
recorded: M / N in a shape stands for "one of the recorded rests on the left / right", and `below` says which segment can
lie below which. The left and the right rest of a shape are kept as pairs. When the head needs M or N, the segment is put
back, once for each possibility. A segment taken from a stack is not put back before the head has moved, so every
pop makes the stack shorter. --deep: how many segments further down a segment remembers (their kinds, without counts).
Start patterns: all (every standard tape), tail (a^x 0 a b^y 0 a b^c 1), danger (a tape with a known unsafe birth, as a control).
It stops at the first danger and prints the chain of shapes. A danger may be false: recorded rests forget the relations
between the counts.
usage: stack_closure.py all|tail|danger [--left 3] [--right 3] [--deep 2] [-t SECONDS] [-c FILE]      (needs pip install z3-solver)"""
import argparse, collections, multiprocessing as mp, os, pickle, sys, time
import cut_closure as C, sympass as S

C.CAP, C.FAR, C.STEPS = 6, 2, 500
NL, NR, DEEP = 3, 3, 2
def piece(key):
    """like cut_closure.piece, but tells where a recorded rest is needed: PM / PN"""
    cons=[]; left=[]; state=None
    if key[0]=='start': right,vs=S.parse(key[1]); cons=[v>=0 for v in vs.values()]+[eval(c,{},vs) for c in key[2]]
    else: state='ABCDEF'.index(key[0]); left=C.blocks(key[1],cons,'l')[::-1]; right=C.blocks(key[2],cons,'r')
    cnt=lambda side:sum(not S.isint(e) for w,e in side)
    sd='right' if key[0]=='start' else 'left'; n0=cnt(right if key[0]=='start' else left); plain=S.Path.step
    def step(p):
        if not p.assume and p.nsteps>1 and (p.nsteps>C.STEPS or cnt(getattr(p,sd))<n0 or p.log and p.log[-1].startswith('loop') and sum(l.startswith('loop') for l in p.log)>=C.LOOPS): p.log.append('cut'); raise S.Open('cut')
        try: return plain(p)
        except S.Open as o:
            if not p.assume: p.log.append('need'+o.args[0])
            raise
    S.Path.step=step
    try: outs=S.run(right,cons,state=state,left=left)
    finally: S.Path.step=plain
    res=set()
    for k,c,i,l in outs:
        if k=='OPEN': res.add(('CUT' if l[-1]=='cut' else 'P'+l[-1][-1],('ABCDEF'[i[0]],strip(C.shape(i[1],c)),strip(C.shape(i[2],c)))))
        else: res.add((k,None))
    return key,res
def strip(s):
    while s and s[-1]=='0': s=s[:-1]
    return s
def sure1(s): return any((c=='1') if isinstance(c,str) else ('1' in c[0] and c[1]>0) for c in s)
def split(s,n,left):
    """near part and recorded segments; the last mark M/N stays on the rest"""
    mark=s[-1] if s and s[-1] in('M','N') else None; b=s[:-1] if mark else s
    units=[]; cur=[]
    for i,c in enumerate(b):
        cur.append(c)
        if not isinstance(c,str) or c=='0' and len(cur)>1 and cur[-2]=='0': units.append(tuple(cur)); cur=[]
    if cur: units.append(tuple(cur))
    if len(units)<=n: return s,[],mark
    near=sum(units[:n],()); rest=units[n:]
    if not left:                                   # every recorded segment but the last holds a counted block
        out=[]; cur=()
        for u in rest:
            cur+=u
            if any(not isinstance(c,str) for c in cur): out.append(cur); cur=()
        rest=out+([cur] if cur else [])
    if left:                                       # every recorded segment must contain a 1
        out=[]; cur=()
        for u in rest:
            cur+=u
            if sure1(cur): out.append(cur); cur=()
        if cur:
            if out: out[-1]+=cur
            else: near+=cur
        rest=out
        if not rest: return near+((mark,) if mark else ()),[],mark
    return near,rest,mark
END='END'
T=('r',(('110',0),'1'),'rest'); B=('r',(('110',0),('10',0),'0','1','0'),'rest')
_co={}
def coarse(seg):
    """the kind of a segment: its words with every repeat blurred"""
    if seg not in _co:
        a=C.CAP,C.ONES; C.CAP,C.ONES=2,2
        try: _co[seg]=C.words((C.merge([c if isinstance(c,str) else (c[0],min(c[1],2)) for c in seg]),))[0]
        finally: C.CAP,C.ONES=a
    return _co[seg]
def sig(g):
    if g==END: return END
    if g in (T,B): return 'rest'
    w=coarse(g[1])
    return (w,)+((g[2] if isinstance(g[2],str) else g[2][:DEEP-1],) if DEEP>1 else ())
class Closure:
    def __init__(s,start,ctxr,below):
        s.below=collections.defaultdict(set); s.dep=collections.defaultdict(set)
        for k,v in below.items(): s.below[k]|=v
        s.cx={}; s.lab={}; s.like={}; s.par={}; s.todo=[]; s.inq=set(); s.cache={}; s.bad=[]; s.need=[]
        s.cx[start]={(None,r) for r in ctxr} or {(None,None)}; s.par[start]=None; s.need.append(start)
    def touch(s,k):
        if k in s.cache:
            if k not in s.inq: s.inq.add(k); s.todo.append(k)
    def label(s,side,g,sg):
        near=s.lab.setdefault((side,C.words((g,))[0],sg),[])
        for o in near:
            if C.covers((0,o,()),(0,g,())): return (side,o,sg)
        near.append(g); return (side,g,sg)
    def link(s,segs,ctx,side):
        """segments nearest first; returns the context of the near part"""
        c=set(ctx)
        for g in reversed(segs):
            up=set()
            for b in c:                                # a segment also remembers what kind of segment lies below it
                l=s.label(side,g,sig(b)); up.add(l)
                if b not in s.below[l]:
                    s.below[l].add(b)
                    for k in s.dep[l]: s.touch(k)
            c=up
        return c
    def add(s,q,L,R,ctx,src,popped=None):
        """ctx: pairs (recorded rest on the left, on the right), None where a side has no rest.
        A segment that was just taken from a stack is not put back: every pop makes the stack shorter, so pops cannot go in circles"""
        nl,sl,ml=split(L,10**9 if popped==1 else NL,True); nr,sr,mr=split(R,10**9 if popped==2 else NR,False)
        if sl: nl=nl+('M',); fl={l:s.link(sl,{l if ml else END},'l') for l in {p[0] for p in ctx}}
        if sr: nr=nr+('N',); fr={r:s.link(sr,{r if mr else END},'r') for r in {p[1] for p in ctx}}
        if sl or sr: ctx={(a,b) for l,r in ctx for a in (fl[l] if sl else (l,)) for b in (fr[r] if sr else (r,))}
        k=(q,nl,nr); near=s.like.setdefault(C.words(k),[])
        for o in near:
            if C.covers(o,k): k=o; break
        else: near.append(k); s.cx[k]=set(); s.par[k]=src; s.need.append(k)
        if not ctx<=s.cx[k]: s.cx[k]|=ctx; s.touch(k)
    def handle(s,k):
        cx=set(s.cx[k])
        for kind,im in sorted(s.cache[k],key=str):
            if kind=='NEXT': continue
            if kind=='CUT': s.add(im[0],im[1],im[2],cx,k)
            elif kind in('PM','PN'):
                m=kind[1]; side=1 if m=='M' else 2; by=collections.defaultdict(set)
                for p in cx: by[p[side-1]].add(p[2-side])
                for g,others in by.items():
                    s.dep[g].add(k); b=s.below[g]; o=b-{END}
                    for t in ([None] if END in b else [])+([m] if o else []):
                        x=list(im); y=C.far(C.merge(im[side][:-1]+g[1]+((t,) if t else ()))); x[side]=y if t else strip(y)
                        low=o if t else {None}
                        s.add(x[0],x[1],x[2],{(a,c) if side==1 else (c,a) for a in low for c in others},k,side)
            elif (kind,k) not in s.bad: s.bad.append((kind,k))
    def stat(s): return '%d configurations, %d not run, %d segments left, %d right, %d problems'%(len(s.cx),len(s.need)+s.npend,sum(g[0]=='l' for g in s.below),sum(g[0]=='r' for g in s.below),len(s.bad))
    def run(s,limit,store):
        t0=last=time.time(); pend=[]; 
        known=pickle.load(open(store,'rb')) if store and os.path.exists(store) else {}
        with mp.get_context('fork').Pool() as P:
            while (s.need or pend or s.todo) and time.time()-t0<limit and not s.bad:
                while s.todo: k=s.todo.pop(); s.inq.discard(k); s.handle(k)
                s.need.sort(key=lambda k:k[0]!='start' and -sum(1 for t in k[1:] for c in t))
                while s.need and len(pend)<8:
                    k=s.need.pop()
                    if k in known: s.cache[k]=known[k]; s.touch(k)
                    else: pend.append(P.apply_async(piece,(k,)))
                for f in [f for f in pend if f.ready()]:
                    pend.remove(f); k,r=f.get(); s.cache[k]=r; known[k]=r; s.touch(k)
                s.npend=len(pend)
                if time.time()-last>30: last=time.time(); s.nsav=getattr(s,'nsav',0)+1; (store and s.nsav%6==0 and pickle.dump(known,open(store,'wb'))); print('%4d s: %s'%(last-t0,s.stat()),file=sys.stderr,flush=True)
                if not s.todo: time.sleep(0.002)
            P.terminate(); s.pend=pend
        s.npend=len(pend)
        if store: pickle.dump(known,open(store+'.tmp','wb')); os.replace(store+'.tmp',store)
        print('%s: %s, %.0f s'%('CLOSED' if not(s.need or pend or s.todo or s.bad) else 'NOT CLOSED',s.stat(),time.time()-t0))
if __name__=='__main__':
    ap=argparse.ArgumentParser(usage=__doc__[__doc__.index('usage:')+7:]); ap.add_argument('start',choices=['all','tail','danger'])
    ap.add_argument('--left',type=int,default=NL); ap.add_argument('--right',type=int,default=NR); ap.add_argument('--deep',type=int,default=DEEP)
    ap.add_argument('-t',type=float,default=600); ap.add_argument('-c'); a=ap.parse_args(); NL,NR,DEEP=a.left,a.right,a.deep
    if a.start=='all': c=Closure(('start','a:x 0 a N',()),{T,B},{T:{END},B:{T,B}})
    else: c=Closure(('start','a:x 0 a b:y 0 a b:c 1' if a.start=='tail' else 'a:x 0 a:2 b:y 0 a b 1',()),set(),{})
    c.npend=0; c.run(a.t,a.c)
    for kind,k in c.bad[:1]:
        print(kind)
        while k: print('    '+C.text(k)); k=c.par[k]
