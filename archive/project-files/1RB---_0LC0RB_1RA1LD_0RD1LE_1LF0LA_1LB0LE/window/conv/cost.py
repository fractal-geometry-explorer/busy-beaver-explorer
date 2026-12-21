from ws import *
from fractions import Fraction as F
def conv(X):
    """returns pattern P (n+1 entries 'D'/'d'), list of wstep positions (new index of widget at each wstep)."""
    m=0; eff=[]
    for t in X:
        if t=='D': eff.append(None); m=2*m+1
        else:
            b=1 if t=='i' else 0; eff.append((b+m)%2); m=(b+m)//2
    n=len(X)
    P=['d' if eff[j]==1 else 'D' for j in range(n)]+['d']
    # type machine: widget starts 011 at new pos 0 before consuming X[1]
    steps=[]; pos=0; g='011'; j=1
    def adv_U(j,pos):
        # U-sweep from X[j]: consumes D/o-eff0... returns (j,pos,g)
        while True:
            if j==n: return j,pos+2,None
            # U consumes X[j] emitting D at pos
            if X[j]!='D' and eff[j]==1: return j+1,pos+1,'011'
            j+=1; pos+=1
    while g is not None and j<n:
        steps.append(pos)
        if g=='010': g='000'
        elif g=='000': g='011'
        elif g=='011': g='001'
        elif g=='110': j,pos,g=adv_U(j,pos)
        elif g=='001':
            if j==n: g=None; pos+=2
            elif X[j]=='D': j+=1; pos+=1; g='110'
            elif eff[j]==0: j+=1; pos+=1; j,pos,g=adv_U(j,pos)
            else: j+=1; pos+=1; g='000'
    return P, steps
def excprof(P):
    e=0; out=[]
    for t in P: out.append(e); e+= -1 if t=='D' else 1
    return out
def bound(w):
    X=list(w); c=pure_carry(X,0,2047)
    if c: X.extend(incNil(c))
    P,steps=conv(X)
    ep=excprof(P)
    ctype=sum(F(2)**ep[p] for p in steps)
    cap=sum(F(2)**ep[j] for j in range(len(P)) if P[j]=='d')
    return ctype, cap, P
def actual(w,cap=2000000):
    X=list(w); c=pure_carry(X,0,2047)
    if c: X.extend(incNil(c))
    T=Tape([],'011',X[1:]); k=0
    while not T.pure() and k<cap:
        T.carry(0,1); k+=1
    return k, T.N
if __name__=='__main__':
    import random
    from conv1 import rnd_frac
    tests=[ (Pre+list("aaaaaaaaaaaaaDaaDD".replace('a','o'))+list("aaaaaaabDabbbbbbD".replace('a','o').replace('b','i'))),
            (Pre+list('o'*8)+list(('o'*11+'i'*6))),
            (Pre+list("o"*19+"i"*5+"Doo")),]
    random.seed(2)
    for _ in range(30):
        f=rnd_frac(random.randint(5,60), lo=random.choice([-3,-10]))
        tests.append(Pre+f+[random.choice('oi') for _ in range(17)])
    for w in tests:
        ct,cp,P=bound(w); k,N=actual(w)
        ok = ''.join(P).startswith(''.join('D' if t=='D' else 'd' for t in N)[:len(P)-2])
        print(k, float(ct), float(cp), float(ct+cp), 'OK' if k<=ct+cp+1 else 'VIOLATION', ok)
