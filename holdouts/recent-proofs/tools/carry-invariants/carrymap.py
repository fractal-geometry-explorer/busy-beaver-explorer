"""Integer-carry transducer of a visit system, derived from the machine table alone.
A visit system (F, B, side): the head enters half-tape X on its first cell in state F and leaves it one cell outside
in state B. A closed letter c has V(c X) = c' V^k(X) for every X, and its orbit c, c', c'', ... stays among such
letters. Then for every word c1..cn of closed letters and every a >= 0
    V^a(c1 W) = orb_c1(a) V^(H_c1(a))(W),
so a calls cross the word as one integer: the 'carry'. This module computes orb and H, checks them against direct
simulation of the machine on random words, and prints the eventually periodic (quasi-affine) form of H."""
import sys, itertools, random, json
from fractions import Fraction
from cscreen import parse, visit, closed
def rules(T,F,B,inw,maxw=7):
    R={}
    for n in range(1,maxw+1):
        for w in itertools.product((0,1),repeat=n):
            r=visit(T,w,F,B,inw)
            if r: R[w]=r
    return R
class Carry:
    def __init__(s,tm,F,B,side,maxw=7):
        s.tm=tm; s.T=parse(tm); s.F=ord(F)-65; s.B=ord(B)-65; s.inw=1 if side=='R' else -1
        s.R=rules(s.T,s.F,s.B,s.inw,maxw); s.ratio=closed(s.R); s.L=sorted(s.ratio,key=lambda w:(len(w),w))
        s.orb={}
        for c in s.L:
            seq=[c]; ks=[]; x=c
            while True:
                y,k=s.R[x]; ks.append(k)
                if y in seq: t=seq.index(y); break
                seq.append(y); x=y
            s.orb[c]=(seq,ks,t)       # seq[i] = letter after i visits (i < len), cycle starts at t
    def step(s,c,a):
        """(letter after a visits, visits passed on)"""
        seq,ks,t=s.orb[c]; n=len(seq)
        if a<n: return seq[a],sum(ks[:a])
        L=n-t; K=sum(ks[t:]); q,r=divmod(a-t,L)
        return seq[t+r], sum(ks[:t])+q*K+sum(ks[t:t+r])
    def form(s,c):
        seq,ks,t=s.orb[c]; L=len(seq)-t; K=sum(ks[t:])
        return dict(letter=''.join(map(str,c)),pre=t,period=L,per_period=K,ratio=str(Fraction(K,L)),
                    orbit=[''.join(map(str,x)) for x in seq])
    def run(s,word,a):
        """carry transducer on a list of letters: returns (new letters, carry out)"""
        out=[]
        for c in word:
            c2,a=s.step(c,a); out.append(c2)
        return out,a
    def direct(s,word,a,limit=10**6):
        """a visits by direct simulation of the machine on the concatenated cells; X opaque (calls counted)."""
        w=tuple(x for c in word for x in c); k=0
        for _ in range(a):
            r=visit(s.T,w,s.F,s.B,s.inw,limit=limit)
            if r is None: return None
            w,kk=r; k+=kk
        return w,k
    def check(s,trials=300,maxlen=6,maxa=40,seed=1):
        rnd=random.Random(seed); bad=0
        for _ in range(trials):
            word=[rnd.choice(s.L) for _ in range(rnd.randint(1,maxlen))]; a=rnd.randint(0,maxa)
            o,k=s.run(word,a); d=s.direct(word,a)
            if d is None or d!=(tuple(x for c in o for x in c),k): bad+=1
        return bad
if __name__=='__main__':
    tm,F,B,side=sys.argv[1:5]
    z=Carry(tm,F,B,side)
    print('closed letters',len(z.L),'mismatches vs direct simulation:',z.check())
    for c in z.L:
        if len(c)<=5: print(json.dumps(z.form(c)))
