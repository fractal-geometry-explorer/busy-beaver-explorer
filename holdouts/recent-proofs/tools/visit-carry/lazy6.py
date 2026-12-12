"""lazy5 with a non-greedy re-encoding. The letter set of a side is every word of length <= 8 whose visit orbit stays
inside the rules (not only the minimal words of a prefix code: e.g. the doubler 0110 next to the digits 00 and 01).
relazify parses the side by dynamic programming with the fewest uncovered cells; each uncovered run becomes an opaque
item (capacity 0, so a visit that reaches it is an overflow, handled exactly by raw simulation)."""
import itertools
from collections import deque
import lazy5
from lazy5 import visit_calls, INF, materialize

class Side6(lazy5.Side):
    def __init__(s, T, sysdef, inward, N=8):
        super().__init__(T, None, inward)
        s.overflows=0; s.raw=0; s.lsteps={}; s.cap=INF
        if not sysdef: return
        F,B,_=sysdef; s.sys=sysdef; s.F='ABCDEF'.index(F); s.B='ABCDEF'.index(B); s.l=0
        s.rules={}
        for n in range(1,N+1):
            for w in itertools.product((0,1),repeat=n):
                r=visit_calls(T,w,s.F,s.B,inward,limit=4000)
                if r: s.rules[w]=r[:2]; s.lsteps[w]=r[2]
        s.closed=set()
        for w in s.rules:
            x=w; seen=set()
            while x in s.rules and x not in seen: seen.add(x); x=s.rules[x][0]
            if x in seen: s.closed.add(w)
        zs=[w for w in s.rules if not any(w)]
        s.blank=min(zs,key=len) if zs else (0,)
        s.maxl=max(map(len,s.rules)) if s.rules else 1
        s.endrule = s.blank in s.rules
        s.lens=sorted({len(w) for w in s.closed})
    def dparse(s, cells, i0):
        n=len(cells); BIG=1<<60
        cost=[BIG]*(n+1); prev=[None]*(n+1); cost[i0]=0
        for i in range(i0,n):
            ci=cost[i]
            if ci==BIG: continue
            if ci+1000<cost[i+1]: cost[i+1]=ci+1000; prev[i+1]=(i,False)
            for m in s.lens:
                j=i+m
                if j>n: break
                if ci+1<cost[j] and tuple(cells[i:j]) in s.closed: cost[j]=ci+1; prev[j]=(i,True)
        items=[]; j=n
        while j>i0:
            i,isl=prev[j]; items.append((tuple(cells[i:j]),isl)); j=i
        items.reverse()
        out=[]
        for c,isl in items:      # merge adjacent uncovered cells into one opaque item
            if not isl and out and not out[-1][1]: out[-1]=(out[-1][0]+c,False)
            else: out.append((c,isl))
        return out
    def relazify(s, keep=6):
        if not s.sys: return
        if len(s.C) < keep+2*s.maxl: return
        if any(p for _,p in s.tail): s.flush()
        cells=list(s.C)+[x for c,_ in s.tail for x in c]
        while cells and cells[-1]==0: cells.pop()
        if len(cells)<keep+2*s.maxl: return
        best=None
        for i in range(keep, keep+s.maxl):
            its=s.dparse(cells,i)
            gaps=sum(len(c) for c,l in its if not l)
            if best is None or gaps<best[0]: best=(gaps,i,its)
        _,i,its=best
        items=[[c,0] for c,_ in its]
        # an uncovered run that happens to be a rule word is a valid letter anyway (rules hold for any word)
        s.C=deque(cells[:i]); s.tail=deque(items)
        while s.tail and not any(s.tail[-1][0]) and s.tail[-1][1]==0: s.tail.pop()
        s.recap()

class Lazy6(lazy5.Lazy3):
    def __init__(z, tm, left=None, right=None):
        super().__init__(tm, None, None)
        z.Ls=Side6(z.T,left,-1); z.Rs=Side6(z.T,right,1)

class Batched6(lazy5.Batched):
    def __init__(z, tm, left=None, right=None):
        lazy5.Lazy3.__init__(z, tm, None, None)
        z.Ls=Side6(z.T,left,-1); z.Rs=Side6(z.T,right,1)
