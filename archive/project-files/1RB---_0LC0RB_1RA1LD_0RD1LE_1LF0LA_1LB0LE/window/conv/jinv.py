from ws import *
from fractions import Fraction as F
import random, math
def decomp(w):
    """w = Pre G F I ; returns dict or None"""
    if w[:40]!=Pre: return None
    I=w[-17:]
    if 'D' in I: return {'bad':'D in I'}
    k=len(w)-17
    while w[k-1]!='D': k-=1
    G=w[40:k]; Fd=w[k:len(w)-17]
    e=-8; mx=-99; s=F(0); 
    for t in G:
        s+=F(2)**e; e+= -1 if t=='D' else 1; mx=max(mx,e)
    e0=e
    fval=sum((F(2)**(e0+j) for j,t in enumerate(Fd) if t=='i'),F(0))
    ok_len = len(Fd)==-e0
    return dict(I=''.join(I), G=G, F=Fd, maxG=mx, SG=s, e0=e0, f=fval, oklen=ok_len)
def rand_word(LG, f_lo, f_hi, I, depth=8, rng=random):
    # G: random walk from -8 staying <= -8
    G=[]; e=-8
    while len(G)<LG:
        if e>=-8: t='D'
        elif e< -8-depth: t=rng.choice('oi')
        else: t=rng.choice('Doi')
        G.append(t); e+= -1 if t=='D' else 1
    if e>-9: G.append('D'); e-=1
    L=-e
    while True:
        x=rng.random()*(f_hi-f_lo)+f_lo
        n=int(x*2**L)
        Fd=['i' if (n>>j)&1 else 'o' for j in range(L)]
        if len(Fd)==L: break
    return Pre+G+Fd+I
if __name__=='__main__':
    random.seed(1)
    I={'I0':I0,'I1':I1}
    for trial in range(40):
        Iname=random.choice(['I0','I1'])
        w=rand_word(random.randint(5,200), 2**-8, 2**-7, I[Iname], depth=random.choice([2,5,15]))
        d=decomp(w)
        try: o,fl=epoch(w)
        except NoFlush: print('NOFLUSH'); continue
        d2=decomp(o)
        if d2 is None or 'bad' in d2: print('OUT',d2); continue
        print(Iname,'fl',fl,'f %.6f -> %.6f'%(float(d['f']),float(d2['f'])),'SG %.2e -> %.2e'%(float(d['SG']),float(d2['SG'])),'maxG',d2['maxG'],d2['oklen'],d2['I']==''.join(I0) and 'I0' or d2['I']==''.join(I1) and 'I1' or d2['I'])
