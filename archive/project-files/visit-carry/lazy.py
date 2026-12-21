"""Lazy visit simulator. The machine is mirrored if needed so the letter system lives on the RIGHT half-tape.
Right tape = concrete cells `R` (list, R[0] next to head) followed by a lazy tail `tail` = list of [letter, pending]
(tail[0] nearest). A visit of the tail (head would step onto tail[0]'s first cell in state F) is pending += 1 and the
head stays, now in state B: V(cX) = c' V^k(X) holds for every X, so visits commute with laziness.
If the head steps onto the tail in another state, tail[0] is forced (its pending visits applied by the letter orbit,
the outgoing calls added to tail[1]) and its cells become concrete."""
import sys, itertools
from visit_screen import parse, visit
def mirror(tm):
    return '_'.join(''.join(r[i:i+3].replace('L','x').replace('R','L').replace('x','R') for i in (0,3)) for r in tm.split('_'))
class Lazy:
    def __init__(s, tm, F, B, side, l):
        if side=='L': tm=mirror(tm)
        s.T=parse(tm); s.F='ABCDEF'.index(F); s.B='ABCDEF'.index(B); s.l=l
        s.rules={}
        for w in itertools.product((0,1),repeat=l):
            r=visit(s.T,w,s.F,s.B,1,limit=4000)
            if r: s.rules[w]=r
        s.L=[]; s.R=[]; s.tail=[]; s.pos=0; s.q=0; s.steps=0; s.visits=0; s.forces=0
        s.blank=(0,)*l; s.res=[0]*l
    def apply(s, c, a):
        """apply a visits to letter c: return (c', out)"""
        out=0; seen={}; seq=[]
        while a>0:
            if c in seen:
                i=seen[c]; cyc=seq[i:]; n=len(cyc); per=sum(k for _,k in cyc)
                full=a//n; out+=full*per; a-=full*n
                for j in range(a): c2,k=s.rules[c]; out+=k; c=c2
                return c,out
            c2,k=s.rules[c]; seen[c]=len(seq); seq.append((c,k)); out+=k; c=c2; a-=1
        return c,out
    def force(s):
        if not s.tail: s.R.extend(s.blank); return
        c,a=s.tail.pop(0); s.forces+=1
        if a:
            c,out=s.apply(c,a)
            if out:
                if not s.tail: s.tail.append([s.blank,0])
                s.tail[0][1]+=out
        s.R.extend(c)
    def relazify(s, keep=8):
        l=s.l
        if not s.tail:
            while s.R and s.R[-1]==0 and len(s.R)>keep: s.R.pop()
            # choose alignment from where visits start (state F at R[0])
            def score(pad):
                R=s.R+[0]*pad; n=0
                while len(R)-l*(n+1)>=0 and tuple(R[len(R)-l*(n+1):len(R)-l*n]) in s.rules: n+=1
                return n
            pad=max(range(l),key=score)
            s.R.extend([0]*pad)
        if len(s.R)%l and s.tail: return
        while len(s.R)>=keep+l:
            c=tuple(s.R[-l:])
            if c not in s.rules: break
            del s.R[-l:]; s.tail.insert(0,[c,0])
        while s.tail and s.tail[-1][0]==s.blank and s.tail[-1][1]==0: s.tail.pop()
    def run(s, n, check=4096):
        T=s.T
        for _ in range(n):
            # head reads cur symbol: cur = R[0] if head on right side? we keep head cell as R[0]
            if not s.R:
                if s.q==s.F and (s.tail or s.blank in s.rules):
                    if not s.tail: s.tail.append([s.blank,0])
                    s.tail[0][1]+=1; s.visits+=1; s.q=s.B; s.pos-=1
                    # head returns one cell outward: move left
                    s.R.insert(0, s.L.pop() if s.L else 0); continue
                s.force(); continue
            if s.q==s.F: s.res[len(s.R)%s.l]+=1
            if s.q==s.F and len(s.R)%s.l==0:
                ls=[tuple(s.R[i:i+s.l]) for i in range(0,len(s.R),s.l)]
                if all(c in s.rules for c in ls):
                    s.tail=[[c,0] for c in ls]+s.tail; s.R=[]
                    if not s.tail: s.tail.append([s.blank,0])
                    s.tail[0][1]+=1; s.visits+=1; s.q=s.B; s.pos-=1
                    s.R.insert(0, s.L.pop() if s.L else 0); continue
            sym=s.R[0]; tr=T[(s.q,sym)]
            if tr is None: return 'HALT'
            w,d,q2=tr; s.R[0]=w; s.q=q2; s.steps+=1
            s.pos+=d
            if d==1:
                s.L.append(s.R.pop(0))
            else:
                s.R.insert(0, s.L.pop() if s.L else 0)
            if s.steps%256==0: s.relazify()
        return None
    def summary(s):
        return dict(steps=s.steps, visits=s.visits, forces=s.forces, left=len(s.L), conc=len(s.R), tail=len(s.tail),
                    maxpend=max([p for _,p in s.tail],default=0).bit_length())

def materialize(z, n):
    """first n cells right of (and including) the head, without changing z"""
    R=list(z.R); tail=[list(x) for x in z.tail]
    while len(R)<n:
        if not tail: R.extend(z.blank); continue
        c,a=tail.pop(0)
        if a:
            c,out=z.apply(c,a)
            if out:
                if not tail: tail.append([z.blank,0])
                tail[0][1]+=out
        R.extend(c)
    return tuple(R[:n])
