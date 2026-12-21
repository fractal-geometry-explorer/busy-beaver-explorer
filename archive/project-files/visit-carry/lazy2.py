"""Two-sided lazy visit simulator (generalizes the #152-#155 counter abstraction to any machine with closed letter systems).
Each side: concrete deque C (C[0] adjacent to the head) + lazy tail of [letter, pending visits].
A side has optional system (F, B, l, rules): V(c X) = c' V^k(X) for its letters (found by visit()).
Head cell h is separate. pos tracks the head position."""
import itertools
from collections import deque
from visit_screen import parse, visit
class Side:
    def __init__(s, T, sysdef, inward):
        s.C=deque(); s.tail=deque(); s.sys=sysdef
        if sysdef:
            F,B,l=sysdef; s.F='ABCDEF'.index(F); s.B='ABCDEF'.index(B); s.l=l; s.blank=(0,)*l
            s.rules={}
            for w in itertools.product((0,1),repeat=l):
                r=visit(T,w,s.F,s.B,inward,limit=4000)
                if r: s.rules[w]=r
        else: s.F=s.B=-1; s.l=1; s.rules={}; s.blank=(0,)
    def apply(s, c, a):
        out=0; seen={}; seq=[]
        while a>0:
            if c in seen:
                i=seen[c]; cyc=seq[i:]; n=len(cyc); per=sum(k for _,k in cyc)
                full=a//n; out+=full*per; a-=full*n
                for _ in range(a): c2,k=s.rules[c]; out+=k; c=c2
                return c,out
            c2,k=s.rules[c]; seen[c]=len(seq); seq.append((c,k)); out+=k; c=c2; a-=1
        return c,out
    def pop(s):
        """next concrete cell (adjacent to head), forcing the tail if needed"""
        if not s.C:
            if not s.tail: return 0
            c,a=s.tail.popleft()
            if a:
                c,out=s.apply(c,a)
                if out:
                    if not s.tail: s.tail.append([s.blank,0])
                    s.tail[0][1]+=out
            s.C.extend(c)
        return s.C.popleft()
    def can_visit(s):
        return s.sys and (s.tail or s.blank in s.rules)
    def lazy_visit(s):
        if not s.tail: s.tail.append([s.blank,0])
        s.tail[0][1]+=1
    def relazify(s, keep=6):
        if not s.sys: return
        l=s.l; C=s.C
        if not s.tail:
            while C and C[-1]==0 and len(C)>keep: C.pop()
            def score(pad):
                R=list(C)+[0]*pad; n=0
                while len(R)-l*(n+1)>=0 and tuple(R[len(R)-l*(n+1):len(R)-l*n]) in s.rules: n+=1
                return n
            pad=max(range(l),key=score); C.extend([0]*pad)
        while len(C)>=keep+l:
            c=tuple(C[i] for i in range(len(C)-l,len(C)))
            if c not in s.rules: break
            for _ in range(l): C.pop()
            s.tail.appendleft([c,0])
        while s.tail and s.tail[-1][0]==s.blank and s.tail[-1][1]==0: s.tail.pop()
    def try_whole(s, h):
        """head cell h starts this half-tape; if [h]+C parses fully into letters, lazify it all"""
        n=1+len(s.C)
        if n%s.l: return False
        cells=[h]+list(s.C)
        ls=[tuple(cells[i:i+s.l]) for i in range(0,n,s.l)]
        if not all(c in s.rules for c in ls): return False
        s.C.clear()
        for c in reversed(ls): s.tail.appendleft([c,0])
        return True
class Lazy2:
    def __init__(z, tm, left=None, right=None):
        z.T=parse(tm); z.Ls=Side(z.T,left,-1); z.Rs=Side(z.T,right,1)
        z.h=0; z.q=0; z.pos=0; z.steps=0; z.visits=[0,0]
    def run(z, n, every=256):
        T=z.T; Ls=z.Ls; Rs=z.Rs
        for _ in range(n):
            q=z.q
            # whole-half-tape visits starting at the head cell
            if q==Rs.F and Rs.try_whole(z.h):
                Rs.lazy_visit(); z.visits[1]+=1; z.q=Rs.B; z.h=Ls.pop(); z.pos-=1; continue
            if q==Ls.F and Ls.try_whole(z.h):
                Ls.lazy_visit(); z.visits[0]+=1; z.q=Ls.B; z.h=Rs.pop(); z.pos+=1; continue
            tr=T[(q,z.h)]
            if tr is None: return 'HALT'
            w,d,q2=tr; z.steps+=1
            if d==1:
                if not Rs.C and q2==Rs.F and Rs.can_visit():
                    z.h=w; Rs.lazy_visit(); z.visits[1]+=1; z.q=Rs.B; continue
                Ls.C.appendleft(w); z.h=Rs.pop(); z.pos+=1
            else:
                if not Ls.C and q2==Ls.F and Ls.can_visit():
                    z.h=w; Ls.lazy_visit(); z.visits[0]+=1; z.q=Ls.B; continue
                Rs.C.appendleft(w); z.h=Ls.pop(); z.pos-=1
            z.q=q2
            if z.steps%every==0: Ls.relazify(); Rs.relazify()
        return None
    def summary(z):
        f=lambda S: dict(conc=len(S.C), tail=len(S.tail), maxpend=max([p for _,p in S.tail],default=0).bit_length())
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
