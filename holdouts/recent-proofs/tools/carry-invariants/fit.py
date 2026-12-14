"""Fit and test integer-carry invariants of a word map, the shape that closed busycoq #152 to #155:
    Inv(T) :=  T = P ++ U ++ S,   xrun(x0, T) >= theta,   hsum(T) >= h
P, S: the longest prefix and suffix shared by the late epoch words. xrun: an affine register read through the word,
x -> alpha_c x + beta_c per letter (alpha_c = the letter's carry ratio, beta_c fitted). hsum: integer weights per letter.
Fit = every late epoch satisfies Inv. Closure test = for many words T near the real ones (splices and mutations of real
middles, filtered by Inv), check legal(T) and Inv(phi(T)). A template with no counterexample is a candidate for a proof
(by hand or in Coq); any counterexample refutes it. Nothing here is a proof."""
import itertools, random
from fractions import Fraction as Fr
def lcp(ws):
    n=min(map(len,ws)); k=0
    while k<n and all(w[k]==ws[0][k] for w in ws): k+=1
    return k
def lcs(ws): return lcp([w[::-1] for w in ws])
def xrun(x,T,al,be):
    for c in T:
        x=al[c]*x+be[c]
    return x
class Fitter:
    def __init__(s,letters,slope,phi,epochs,late=8):
        s.Ls=letters; s.slope={c:Fr(slope[c]) for c in letters}; s.phi=phi; s.E=epochs; s.late=epochs[-late:]
        s.p=lcp(s.late); s.s=lcs(s.late)
        s.P=s.late[0][:s.p]; s.S=s.late[0][len(s.late[0])-s.s:] if s.s else []
    def aff(s,w,be):
        sl,k=Fr(1),Fr(0)          # xrun(x,w) = sl*x + k
        for c in w: sl,k=s.slope[c]*sl, s.slope[c]*k+be[c]
        return sl,k
    def templates(s,betas=(-2,-1,0),thetas=(2,4,8),hws=(-1,0,1)):
        for be in itertools.product(betas,repeat=len(s.Ls)):
            B=dict(zip(s.Ls,be)); A=[s.aff(w,B) for w in s.late]
            for theta in thetas:
                x0=max((theta-k)/sl for sl,k in A)     # smallest start value that every late epoch passes
                for hw in itertools.product(hws,repeat=len(s.Ls)):
                    H=dict(zip(s.Ls,hw)); hv=[sum(H[c] for c in w) for w in s.late]
                    yield dict(beta=dict(zip(s.Ls,be)),x0=x0,theta=theta,hw=H,h=min(hv))
    def inv(s,t,T):
        if T[:s.p]!=s.P or (s.s and T[len(T)-s.s:]!=s.S) or len(T)<s.p+s.s: return False
        if sum(t['hw'][c] for c in T)<t['h']: return False
        return xrun(Fr(t['x0']),T,s.slope,t['beta'])>=t['theta']
    def samples(s,n,seed=0):
        rnd=random.Random(seed); mids=[w[s.p:len(w)-s.s] for w in s.late]
        for _ in range(n):
            a,b=rnd.choice(mids),rnd.choice(mids); i=rnd.randrange(len(a)+1); j=rnd.randrange(len(b)+1)
            U=list(a[:i])+list(b[j:])
            for _ in range(rnd.randint(0,3)):
                if U: U[rnd.randrange(len(U))]=rnd.choice(s.Ls)
            if rnd.random()<0.5:   # adversarial: a run of one letter (e.g. many digits, which drain the carry)
                k=rnd.randrange(len(U)+1); U[k:k]=[rnd.choice(s.Ls)]*rnd.choice((1,2,4,8,16,32,64,128))
            if rnd.random()<0.3 and U:   # cut a piece out
                k=rnd.randrange(len(U)); del U[k:k+rnd.choice((1,4,16,64,256))]
            yield list(s.P)+U+list(s.S)
    def test(s,t,n=300,seed=0):
        tried=bad=0
        for T in s.samples(n,seed):
            if not s.inv(t,T): continue
            tried+=1; T2,legal=s.phi(T)
            if not legal or not s.inv(t,T2): bad+=1
        return tried,bad
