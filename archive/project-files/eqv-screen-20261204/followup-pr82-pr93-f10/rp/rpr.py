"""SimW + frozen regions: far tape segments grouped into Region blocks whose crossings are simulated once and cached."""
import sys
sys.path.insert(0,'/home/user/eqv/rp')
from rpw import *
import rp
class Exit(Exception): pass
_rtab={}
class Region:
    __slots__=('ents','h','ncells','__weakref__')
    def __init__(s,ents): s.ents=ents; s.h=hash(tuple((id(b),c) for b,c in ents))
    def __hash__(s): return s.h
    def __eq__(s,o): return s is o
    def __repr__(s): return 'R%d'%len(s.ents)
def Rg(ents):
    key=tuple((id(b),c) for b,c in ents)
    r=_rtab.get(key)
    if r is None: r=Region(tuple((b,c) for b,c in ents)); _rtab[key]=r; r.ncells=None
    return r
class SimR(SimW):
    def __init__(s,M,shared=None,**kw):
        SimW.__init__(s,M,**kw); s.exit_on_empty=False; s.inproof=False; s.always_canon=True; s.ctop=24; s.compose=None; s.K=40; s.G=24; s.substeps=0
        if shared is not None: s.cache=shared
    def basic(s,L,R,q,d,limL=0,limR=0):
        if s.exit_on_empty:
            ahead=R if d==1 else L; lim=limR if d==1 else limL
            if not ahead or len(ahead)<=lim:
                if s.inproof or lim>0: raise Amb('edge')
                raise Exit(d)
        r=SimW.basic(s,L,R,q,d,limL,limR)
        if s.always_canon:
            s.canon_top(L,0,s.ctop); s.canon_top(R,1,s.ctop)
        return r
    def popone(s,st,lim):
        if s.exit_on_empty and (not st or len(st)<=lim): raise Amb('edge') if (s.inproof or lim>0) else Exit(0)
        return SimW.popone(s,st,lim)
    def prove1(s,*a):
        old=s.inproof; s.inproof=True
        try: return SimW.prove1(s,*a)
        finally: s.inproof=old
    def blocktrans(s,q,d,b):
        if not isinstance(b,Region): return SimW.blocktrans(s,q,d,b)
        key=(q,d,b)
        r=s.cache.get(key)
        if r is not None: return r
        sub=SimR(s.Mstr,shared=s.cache); sub.exit_on_empty=True; sub.K=s.K; sub.G=s.G
        ents=list(b.ents)
        if d==1: sub.L=Stk([],0); sub.R=Stk([[x,c] for x,c in reversed(ents)],1)
        else: sub.L=Stk([[x,c] for x,c in ents],0); sub.R=Stk([],1)
        sub.q=q; sub.d=d; n=0
        try:
            while True:
                if n%2000==0: sub.canon(sub.L,0); sub.canon(sub.R,1)
                sub.step(); n+=1
        except Exit as e:
            pass
        out=[list(x) for x in sub.L]+[list(x) for x in reversed(sub.R)]
        nb=Rg(out)
        s.substeps+=n+sub.substeps
        r=(nb,sub.q,sub.d,n); s.cache[key]=r; return r
    def canon(s,st,side):
        SimW.canon(s,st,side)
        if len(st)<=s.K+2*s.G: return
        j=len(st)-s.K
        bottom=st[:j]; top=st[j:]
        # group into regions (left-to-right content)
        while len(bottom)>2*s.G:
            nb=[]
            for i in range(0,len(bottom),s.G):
                chunk=bottom[i:i+s.G]
                ents=chunk if side==0 else chunk[::-1]
                if any(not isinstance(c,int) for _,c in ents): nb.extend(chunk); continue
                nb.append([Rg(ents),1])
            # merge equal adjacent
            mb=[]
            for e in nb:
                if mb and mb[-1][0] is e[0] and isinstance(e[1],int): mb[-1]=[e[0],mb[-1][1]+e[1]]
                else: mb.append(e)
            if len(mb)>=len(bottom): break
            bottom=mb
        st[:]=bottom+top
_orig_init=SimR.__init__
def _init(s,M,shared=None,**kw):
    _orig_init(s,M,shared,**kw); s.Mstr=M
SimR.__init__=_init
def _canon_top(s,st,side,n=400):
    if len(st)<=8: return
    j=max(0,len(st)-n)
    top=Stk(st[j:],side); SimW.canon(s,top,side)
    st[j:]=top
    # merge across the seam
    if j>0 and len(st)>j and st[j-1][0] is st[j][0] and isinstance(st[j-1][1],int) and isinstance(st[j][1],int):
        st[j-1]=[st[j-1][0],st[j-1][1]+st[j][1]]; del st[j]
SimR.canon_top=_canon_top
_orig_step=SimR.step
def _step(s):
    s._ctr=getattr(s,'_ctr',0)+1
    if s._ctr%512==0 and not s.inproof:
        s.canon_top(s.L,0); s.canon_top(s.R,1)
    return _orig_step(s)
SimR.step=_step
