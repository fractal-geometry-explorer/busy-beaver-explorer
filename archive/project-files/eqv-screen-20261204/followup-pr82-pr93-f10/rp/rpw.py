"""rp with variable-length word blocks."""
import sys
sys.path.insert(0,'/home/user/eqv/rp')
from rp import *
class LongWord(Exception): pass
_tab={}
class Word:
    __slots__=('t','h','__weakref__')
    def __init__(s,t): s.t=t; s.h=hash(t)
    def __hash__(s): return s.h
    def __eq__(s,o): return s is o
    def __len__(s): return len(s.t)
    def __repr__(s): return 'W%d'%len(s.t)
def W(t):
    t=tuple(t); w=_tab.get(t)
    if w is None: w=Word(t); _tab[t]=w
    return w
class SimW(Sim):
    def __init__(s,M,**kw):
        Sim.__init__(s,M,1,**kw); s.zero=W((0,)); s.comp={}; s.compose=s._compose
    def _compose(s,st,side):
        if s._compose_c(st,side,foldonly=True): return
        if s._compose_e(st,side): return
        s._compose_c(st,side)
    def _compose_c(s,st,side,foldonly=False):
        # expand small top entries into cells, far-to-near
        tot=0; idx=len(st)
        while idx>0:
            b,c=st[idx-1]
            if not isinstance(b,Word) or not isinstance(c,int): break
            sz=len(b.t)*c
            if sz>256 or tot+sz>600: break
            tot+=sz; idx-=1
        if idx==len(st) or tot<4: return
        cells=[]
        for b,c in st[idx:]:     # entries from farther to nearer
            w=b.t if side==0 else b.t[::-1]   # far-to-near order of the word's cells
            cells.extend(w*c)
        below=st[idx-1] if idx>0 else None
        if below is not None and isinstance(below[0],Word) and len(below[0].t)>=2:
            X=below[0].t if side==0 else below[0].t[::-1]; P=len(X)
            k=0
            while len(cells)-k*P>=P and tuple(cells[k*P:(k+1)*P])==X: k+=1
            if k>0:
                rest=cells[k*P:]
                del st[idx:]; st[-1]=[below[0],add(below[1],k)]
                s._recells(st,side,rest); return True
        if foldonly: return False
        n=len(cells)
        for P in range(2,n//2+1):
            if cells[n-P:]==cells[n-2*P:n-P]:
                x=cells[n-P:]; k=2
                while n-(k+1)*P>=0 and cells[n-(k+1)*P:n-k*P]==x: k+=1
                far=cells[:n-k*P]
                del st[idx:]
                s._recells(st,side,far)
                Wx=W(x if side==0 else x[::-1])
                if st and st[-1][0] is Wx: st[-1]=[Wx,add(st[-1][1],k)]
                else: st.append([Wx,k])
                return
    def _compose_e(s,st,side):
        n=len(st)
        for p in (1,2,3,4):
            if n<p+1: break
            top=st[n-p:]
            if not all(isinstance(e[1],int) and e[1]<=100000 and isinstance(e[0],Word) for e in top): continue
            if p==1 and True: 
                # p==1 merges are done by push itself
                continue
            seq=tuple((e[0],e[1]) for e in top)
            key=(side,seq)
            C=s.comp.get(key)
            below=st[n-p-1]
            if C is not None and below[0] is C:
                del st[n-p:]; st[-1]=[C,add(below[1],1)]; return s._compose_e(st,side) or True
            if n>=2*p and tuple((e[0],e[1]) for e in st[n-2*p:n-p])==seq:
                if C is None:
                    cells=[]
                    order=top[::-1] if side==1 else top   # left-to-right
                    for b,c in order: cells.extend(b.t*c)
                    if len(cells)>60000: continue
                    C=W(cells); s.comp[key]=C
                del st[n-2*p:]
                if st and st[-1][0] is C: st[-1]=[C,add(st[-1][1],2)]
                else: st.append([C,2])
                return s._compose_e(st,side) or True

    def canon(s,st,side):
        out=Stk([],side); buf=[]
        def flush():
            i=0; n=len(buf)
            while i<n:
                best=None
                for P in range(1,65):
                    if i+2*P>n: break
                    k=1
                    while i+(k+1)*P<=n and buf[i+k*P:i+(k+1)*P]==buf[i:i+P]: k+=1
                    if k>=2 and (k*P>=3 or P==1) and (best is None or k*P>best[0]*best[1]): best=(k,P)
                if best:
                    k,P=best; x=buf[i:i+P]; w=W(x if side==0 else x[::-1]); s._app(out,w,k); i+=k*P
                else:
                    s._app(out,W((buf[i],)),1); i+=1
            buf.clear()
        for b,c in st:
            if isinstance(b,Word) and isinstance(c,int) and len(b.t)*c<=256:
                w=b.t if side==0 else b.t[::-1]; buf.extend(w*c)
            else:
                flush(); s._app(out,b,c)
        flush()
        out2=Stk([],side)
        for b,c in out:
            s._app(out2,b,c)
            if isinstance(c,int): s._compose_e(out2,side)
        st[:]=out2
    @staticmethod
    def _app(st,b,c):
        if st and st[-1][0] is b: st[-1]=[b,add(st[-1][1],c)]
        else: st.append([b,c])
    def _recells(s,st,side,cells):
        for c in cells:
            w=W((c,))
            if st and st[-1][0] is w: st[-1]=[w,add(st[-1][1],1)]
            else: st.append([w,1])
    def blocktrans(s,q,d,b):
        key=(q,d,b)
        r=s.cache.get(key)
        if r is not None: return r
        c=list(b.t); K=len(c); h=0 if d==1 else K-1; n=0; lim=200*K*K+10**5
        T=s.T
        while 0<=h<K:
            tr=T[(q,c[h])]
            if tr is None: r=('H',W(c),q,h); s.cache[key]=r; return r
            c[h]=tr[0]; h+=tr[1]; q=tr[2]; n+=1
            if n>lim: raise LongWord((q,d,len(b)))
        r=(W(c),q,1 if h>=K else -1,n); s.cache[key]=r; return r
def _push(st,b,c):
    if st and st[-1][0]==b: st[-1]=[b,st[-1][1]+c]
    else: st.append([b,c])
def to_Lstack(runs_nearest_first):
    st=Stk([],0)
    for w,c in reversed(runs_nearest_first):   # farthest first -> bottom
        b=W(reversed(w))
        _push(st,b,c)
    return st
def to_Rstack(runs_nearest_first):
    st=Stk([],1)
    for w,c in reversed(runs_nearest_first):
        _push(st,W(w),c)
    return st
