"""Segment engine (prototype): tok.Sim plus runs of digits stored as one item ('G', Seg), crossed in O(1)."""
from collections import deque
from tok import Sim, bits, parse_left, parse_right, Halt, SR, SL, SJ
class Seg:
    __slots__=('ds','sm')
    def __init__(s, ds): s.ds=deque(ds); s.sm=sum(ds)
def gbits(seg, side):
    if side=='R': return ''.join('1'+'11'*n+'00' for n in seg.ds)
    return ''.join('1'+'01'*(n+1) for n in seg.ds)
class SegSim(Sim):
    def __init__(s):
        super().__init__(); s.nfast=0
    # ---- pushing digits with merging
    def pushR_digit(s,n):
        R=s.R
        if R and R[-1][0]=='G': g=R[-1][1]; g.ds.appendleft(n); g.sm+=n
        elif R and R[-1][0]=='D': m=R.pop()[1]; R.append(('G',Seg([n,m])))
        else: R.append(('D',n))
    def pushL_digit(s,n):
        L=s.L
        if L and L[-1][0]=='G': g=L[-1][1]; g.ds.append(n); g.sm+=n
        elif L and L[-1][0]=='S': m=L.pop()[1]; L.append(('G',Seg([m,n])))
        else: L.append(('S',n))
    def pushR_seg(s,g):
        R=s.R
        if R and R[-1][0]=='G':
            h=R[-1][1]
            if len(h.ds)>=len(g.ds):
                h.ds.extendleft(reversed(g.ds)); h.sm+=g.sm
            else:
                g.ds.extend(h.ds); g.sm+=h.sm; R[-1]=('G',g)
        elif R and R[-1][0]=='D':
            m=R.pop()[1]; g.ds.append(m); g.sm+=m; R.append(('G',g))
        else: R.append(('G',g))
    def pushL_seg(s,g):
        L=s.L
        if L and L[-1][0]=='G':
            h=L[-1][1]
            if len(h.ds)>=len(g.ds): h.ds.extend(g.ds); h.sm+=g.sm
            else: g.ds.extendleft(reversed(h.ds)); g.sm+=h.sm; L[-1]=('G',g)
        elif L and L[-1][0]=='S':
            m=L.pop()[1]; g.ds.appendleft(m); g.sm+=m; L.append(('G',g))
        else: L.append(('G',g))
    def peel(s, W):
        """make sure the W items nearest the head on each side are not segments"""
        for side in (s.L, s.R):
            i=1
            while i<=W and i<=len(side):
                k,v=side[-i]
                if k=='G':
                    if side is s.L:
                        n=v.ds.pop(); v.sm-=n
                        if not v.ds: side.pop(-i)
                        side.insert(len(side)-i+1,('S',n)) if v.ds else side.insert(len(side)-i+1,('S',n))
                    else:
                        n=v.ds.popleft(); v.sm-=n
                        if not v.ds: side.pop(-i)
                        side.insert(len(side)-i+1,('D',n))
                    if v.ds and len(v.ds)==1:
                        j=side.index(('G',v)) if False else None
                i+=1
    def window(s, W):
        s.peel(W)
        return super().window(W)
    def raw(s):
        nL=len(s.L); 
        super().raw()
    def step(s):
        m=s.mode; L=s.L; R=s.R
        if m=='R' and R:
            k,v=R[-1]
            if k=='G': R.pop(); s.steps+=6*v.sm+3*len(v.ds); s.pushL_seg(v); s.nfast+=1; return
            if k=='D': R.pop(); s.steps+=SR(v); s.pushL_digit(v); s.nrule+=1; return
        elif m in 'LJ' and L:
            k,v=L[-1]
            if m=='L':
                if k=='G': L.pop(); s.steps+=2*v.sm+5*len(v.ds); s.pushR_seg(v); s.nfast+=1; return
                if k=='S': L.pop(); s.steps+=SL(v); s.pushR_digit(v); s.nrule+=1; return
            else:
                if k=='G':
                    n=v.ds.pop(); v.sm-=n
                    if not v.ds: L.pop()
                    s.steps+=SJ(n); s.pushR_digit(n+1); s.mode='L'; s.nrule+=1; return
                if k=='S': L.pop(); s.steps+=SJ(v); s.pushR_digit(v+1); s.mode='L'; s.nrule+=1; return
        s.raw()
def full(s):
    def b(t, side):
        if t[0]=='G': return gbits(t[1],side)
        return bits(t)
    lb=''.join(b(t,'L') for t in s.L); rb=''.join(b(t,'R') for t in s.R[::-1])
    if s.mode=='R': return lb+'0100'+rb, len(lb), 'A'
    if s.mode=='L': return lb+'1'+rb, len(lb)-1, 'B'
    if s.mode=='J': return lb+'100'+rb, len(lb)-1, 'C'
    return lb+rb, len(lb)-(1 if s.dir<0 else 0), s.q
