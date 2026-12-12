"""Two-sided lazy visit simulator with overflow (generalizes busycoq #152-#155).

Each side of the head: concrete cells C (C[0] adjacent to the head) + lazy tail of [letter, pending visits].
A side's letter system (F, B, l): rules V(c X) = c' V^k(X) for fixed-width letters c, found by simulation.
A visit to the tail is pending += 1 (O(1)).

If the blank letter has a rule, visits never reach the end. Otherwise a visit whose call chain reaches the blank end
does something else (an overflow). The side keeps cap = number of visits it can absorb before an overflow
(each visit lowers it by 1). On an overflow visit the tail is flushed and rebuilt as a concrete stack of frames:
letter j holds the cells it has at the moment it makes the call that overflows. The head is put on the blank end in
state F and raw simulation continues. This is exact: a Turing machine keeps its call stack on the tape."""
import itertools
from collections import deque
from visit_screen import parse

def visit_calls(T, w, F, B, inward, stop=None, limit=100000):
    """simulate V(w X), X opaque; entering X in state F is a call. Returns (w', k), or, with stop=t, the cells at the
    moment of the t-th call (before it). None if not a visit."""
    tape=list(w); p=0; s=F; k=0; n=len(w); st=0
    for _ in range(limit):
        if p==n:
            if s!=F: return None
            k+=1
            if stop==k: return (tuple(tape),st)
            p=n-1; s=B; continue
        if p<0: return (tuple(tape),k,st) if (s==B and stop is None) else None
        tr=T[(s,tape[p])]
        if tr is None: return None
        tape[p]=tr[0]; p+=tr[1]*inward; s=tr[2]; st+=1
    return None

INF=float('inf')
class Side:
    def __init__(s, T, sysdef, inward):
        s.T=T; s.inw=inward; s.C=deque(); s.tail=deque(); s.sys=sysdef; s.cap=INF; s.overflows=0; s.lsteps={}; s.raw=0
        if sysdef:
            F,B,l=sysdef; s.F='ABCDEF'.index(F); s.B='ABCDEF'.index(B); s.l=l
            s.rules={}
            if l>0:
                for w in itertools.product((0,1),repeat=l):
                    r=visit_calls(T,w,s.F,s.B,inward,limit=4000)
                    if r: s.rules[w]=r[:2]; s.lsteps[w]=r[2]
                s.blank=(0,)*l
            else:   # variable width: minimal words (no proper prefix has a rule), length <= 7
                for n in range(1,8):
                    for w in itertools.product((0,1),repeat=n):
                        if any(w[:m] in s.rules for m in range(1,n)): continue
                        r=visit_calls(T,w,s.F,s.B,inward,limit=4000)
                        if r: s.rules[w]=r[:2]; s.lsteps[w]=r[2]
                zs=[w for w in s.rules if not any(w)]
                s.blank=zs[0] if zs else (0,)
            s.maxl=max(map(len,s.rules)) if s.rules else 1
            s.endrule = s.blank in s.rules
        else: s.F=s.B=-1; s.l=1; s.rules={}; s.blank=(0,); s.endrule=False; s.maxl=1
    def apply(s, c, a, count=False):
        out=0; seen={}; seq=[]
        while a>0:
            if c in seen:
                i=seen[c]; cyc=seq[i:]; n=len(cyc); per=sum(k for _,k in cyc)
                full=a//n; out+=full*per; a-=full*n
                if count: s.raw+=full*sum(s.lsteps[y] for y,_ in cyc)
                for _ in range(a):
                    c2,k=s.rules[c]; out+=k
                    if count: s.raw+=s.lsteps[c]
                    c=c2
                return c,out
            c2,k=s.rules[c]; seen[c]=len(seq); seq.append((c,k)); out+=k
            if count: s.raw+=s.lsteps[c]
            c=c2; a-=1
        return c,out
    def apply_safe(s, c, a):
        """like apply, but None if some visit would hit a letter without a rule"""
        out=0; seen={}; seq=[]
        while a>0:
            if c not in s.rules: return None
            if c in seen:
                i=seen[c]; cyc=seq[i:]; n=len(cyc); per=sum(k for _,k in cyc)
                full=a//n; out+=full*per; a-=full*n
                for _ in range(a): c2,k=s.rules[c]; out+=k; c=c2
                return c,out
            c2,k=s.rules[c]; seen[c]=len(seq); seq.append((c,k)); out+=k; c=c2; a-=1
        return c,out
    def flush(s):
        carry=0
        for it in s.tail:
            it[1]+=carry; c,out=s.apply(it[0],it[1],True); it[0]=c; it[1]=0; carry=out
        if carry:
            if s.endrule:
                s.tail.append([s.blank,carry]); s.flush()
            else: raise RuntimeError('missed overflow')
    def orbit(s, c):
        """(pre, cyc, bad): visit orbit of c as lists of (letter, k); bad=True if it reaches a letter without a rule
        (then pre ends just before that letter and cyc is empty)"""
        oc=s.__dict__.setdefault('_orb',{})
        if c in oc: return oc[c]
        seq=[]; seen={}; x=c
        while True:
            if x not in s.rules: r=(seq,[],True); break
            if x in seen: i=seen[x]; r=(seq[:i],seq[i:],False); break
            seen[x]=len(seq); c2,k=s.rules[x]; seq.append((x,k)); x=c2
        oc[c]=r; return r
    def letter_cap(s, c, nxt):
        """max v such that v visits to c stay within the rules and forward at most nxt calls"""
        pre,cyc,bad=s.orbit(c)
        v=0; f=0
        for _,k in pre:
            if nxt!=INF and f+k>nxt: return v
            f+=k; v+=1
        if bad: return v
        per=sum(k for _,k in cyc)
        if nxt==INF or per==0: return INF
        full=(nxt-f)//per; v+=full*len(cyc); f+=full*per
        for _,k in cyc:
            if f+k>nxt: return v
            f+=k; v+=1
        return v
    def caps(s):
        """caps[j] = visits absorbable by tail[j:] (tail flushed). caps[len] = 0 at a blank end without a rule."""
        n=len(s.tail); cp=[0]*(n+1); cp[n]=INF if s.endrule else 0
        for j in range(n-1,-1,-1): cp[j]=s.letter_cap(s.tail[j][0],cp[j+1])
        return cp
    def recap(s):
        if not s.sys: s.cap=INF; return
        s.flush(); s.cap=s.caps()[0]
    def pop(s):
        if not s.C:
            if not s.tail: return 0
            s.flush()
            c,a=s.tail.popleft()
            if a:
                c,out=s.apply(c,a,True)
                if out:
                    if not s.tail: s.tail.append([s.blank,0])
                    s.tail[0][1]+=out
            s.C.extend(c)
            s.recap()
        return s.C.popleft()
    def can_visit(s):
        return s.sys and (s.tail or s.endrule)
    def lazy_visit(s):
        """returns None for an absorbed visit, or the list of frame cells (head side first) for an overflow"""
        if s.cap>0:
            if not s.tail: s.tail.append([s.blank,0])
            s.tail[0][1]+=1
            if s.cap!=INF: s.cap-=1
            return None
        s.flush(); s.overflows+=1
        frames=[]; rest=[]
        items=list(s.tail)
        j=0
        while j<len(items):
            c=items[j][0]
            if c not in s.rules:
                for it in items[j:]: rest.extend(it[0])
                break
            nxt=s.capsfrom_list(items, j+1)
            t=(0 if nxt==INF else nxt)+1
            if nxt and nxt!=INF and j+1<len(items):
                items[j+1][1]+=nxt
                carry=0
                for it in items[j+1:]:
                    it[1]+=carry; r=s.apply(it[0],it[1],True)
                    it[0],carry=r; it[1]=0
                assert carry==0
            fr=visit_calls(s.T,c,s.F,s.B,s.inw,stop=t)
            assert fr is not None, 'frame'
            frames.extend(fr[0]); s.raw+=fr[1]; j+=1
        s.tail.clear(); s.recap()
        return (frames, rest)
    def capsfrom_list(s, items, j0):
        cp=INF if s.endrule else 0
        for j in range(len(items)-1,j0-1,-1): cp=s.letter_cap(items[j][0],cp)
        return cp
    def capsfrom(s, j0):
        n=len(s.tail); cp=[0]*(n+1); cp[n]=INF if s.endrule else 0
        for j in range(n-1,j0-1,-1): cp[j]=s.letter_cap(s.tail[j][0],cp[j+1])
        return cp[j0:]
    def parse_full(s, cells, allow_pad):
        """split cells into rule letters exactly (prefix code, greedy). With allow_pad, a final partial letter may be
        completed by zeros (the blank beyond), or the last <= 8 cells may form a terminal word without a rule.
        Returns list of letters or None."""
        out=[]; i=0; n=len(cells); R=s.rules; M=s.maxl
        while i<n:
            if allow_pad and n-i<=8 and s.parse_full(cells[i:], False) is None:
                t=tuple(cells[i:])
                if any(t): out.append(t)
                return out
            for m in range(1,M+1):
                w=tuple(cells[i:i+m])
                if len(w)<m:
                    if allow_pad:
                        w=w+(0,)*(m-len(w))
                        if w in R: out.append(w); return out
                    continue
                if w in R: out.append(w); i+=m; break
            else: return None
        return out
    def greedy(s, cells, i):
        """greedy prefix-code parse from i; returns (letters, j) where j is where it stopped"""
        R=s.rules; M=s.maxl; n=len(cells); out=[]
        while i<n:
            for m in range(1,M+1):
                if i+m<=n and tuple(cells[i:i+m]) in R: out.append(tuple(cells[i:i+m])); i+=m; break
            else: break
        return out, i
    def relazify(s, keep=6):
        """Re-encode the concrete cells (and the tail, if it has no pending visits) as: keep cells near the head,
        then the longest run of rule letters, then one opaque item holding whatever follows (calls never enter it:
        its capacity is 0, so reaching it is an overflow, handled exactly)."""
        if not s.sys: return
        C=s.C
        merged = all(p==0 for _,p in s.tail)
        cells=list(C)+([x for c,_ in s.tail for x in c] if merged else [])
        if merged:
            while cells and cells[-1]==0: cells.pop()
        n=len(cells)
        if n<keep+2*s.maxl: return
        best=None
        for i in range(keep, keep+s.maxl+1):
            ls,j=s.greedy(cells,i)
            if best is None or j-i>best[2]-best[0]: best=(i,ls,j)
        i,ls,j=best
        if j-i<2*s.maxl: return
        newC=cells[:i]; rest=cells[j:]
        items=[[c,0] for c in ls]
        if rest:
            if not merged: return   # cells between the letters and the old tail must stay as they are
            if any(rest): items.append([tuple(rest),0])
        old = [] if merged else list(s.tail)
        s.C=deque(newC); s.tail=deque(items+old)
        while s.tail and not any(s.tail[-1][0]) and s.tail[-1][1]==0: s.tail.pop()
        s.recap()
    def try_whole(s, h):
        cells=[h]+list(s.C)
        ls=s.parse_full(cells, not s.tail)
        if not ls or ls[0] not in s.rules: return False
        cap=s.cap if s.tail else (INF if s.endrule else 0)
        for c in reversed(ls): cap=s.letter_cap(c,cap)
        if cap==0: return False   # the visit would overflow at once: leave it to raw simulation
        s.C.clear()
        for c in reversed(ls): s.tail.appendleft([c,0])
        s.cap=cap
        return True

class Lazy3:
    def __init__(z, tm, left=None, right=None):
        z.T=parse(tm); z.Ls=Side(z.T,left,-1); z.Rs=Side(z.T,right,1)
        z.h=0; z.q=0; z.pos=0; z.steps=0; z.visits=[0,0]
    def _overflow(z, side, cells):
        # head walks over the frames onto the blank end, in state F
        near, far = (z.Ls, z.Rs) if side is z.Rs else (z.Rs, z.Ls)
        d = 1 if side is z.Rs else -1
        frames,rest=cells
        for x in frames: near.C.appendleft(x)
        near.recap()
        if rest: z.h=rest[0]; side.C.extend(rest[1:])
        else: z.h=0
        z.pos+=d*(len(frames)+1); z.q=side.F
    def run(z, n, every=256):
        T=z.T; Ls=z.Ls; Rs=z.Rs
        for _ in range(n):
            q=z.q
            if q==Rs.F and Rs.sys and Rs.try_whole(z.h):
                r=Rs.lazy_visit(); z.visits[1]+=1
                if r is None: z.q=Rs.B; z.h=Ls.pop(); z.pos-=1
                else: z.pos-=1; z._overflow(Rs,r)
                continue
            if q==Ls.F and Ls.sys and Ls.try_whole(z.h):
                r=Ls.lazy_visit(); z.visits[0]+=1
                if r is None: z.q=Ls.B; z.h=Rs.pop(); z.pos+=1
                else: z.pos+=1; z._overflow(Ls,r)
                continue
            tr=T[(q,z.h)]
            if tr is None: return 'HALT'
            w,d,q2=tr; z.steps+=1
            if d==1:
                if not Rs.C and q2==Rs.F and Rs.can_visit():
                    r=Rs.lazy_visit(); z.visits[1]+=1
                    if r is None: z.h=w; z.q=Rs.B; continue
                    Ls.C.appendleft(w); z._overflow(Rs,r); continue
                Ls.C.appendleft(w); z.h=Rs.pop(); z.pos+=1
            else:
                if not Ls.C and q2==Ls.F and Ls.can_visit():
                    r=Ls.lazy_visit(); z.visits[0]+=1
                    if r is None: z.h=w; z.q=Ls.B; continue
                    Rs.C.appendleft(w); z._overflow(Ls,r); continue
                Rs.C.appendleft(w); z.h=Ls.pop(); z.pos-=1
            z.q=q2
            if z.steps%every==0: Ls.relazify(); Rs.relazify()
        return None
    def rawsteps(z):
        """raw TM steps represented so far (pending visits not yet applied are counted after a flush)"""
        for S in (z.Ls,z.Rs):
            if S.sys: S.flush()
        return z.steps+z.Ls.raw+z.Rs.raw
    def summary(z):
        f=lambda S: dict(conc=len(S.C), tail=len(S.tail), bits=max([p for _,p in S.tail],default=0).bit_length(),
                         cap=(S.cap if S.cap==INF else S.cap.bit_length()), ovf=S.overflows)
        return dict(steps=z.steps, visits=z.visits, pos=z.pos, L=f(z.Ls), R=f(z.Rs))

def materialize(S, n):
    C=list(S.C); tail=[list(x) for x in S.tail]
    while len(C)<n:
        if not tail: C.extend(S.blank); continue
        c,a=tail.pop(0)
        if a:
            c,out=S.apply(c,a)
            if out:
                if not tail: tail.append([S.blank,0])
                tail[0][1]+=out
        C.extend(c)
    return tuple(C[:n])
