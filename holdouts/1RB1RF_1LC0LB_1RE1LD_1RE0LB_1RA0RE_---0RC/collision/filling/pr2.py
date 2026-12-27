# distribution over end fronts at each flip, all residues of the visit counts equally likely
from ex2 import *
from fractions import Fraction as Fr
import collections
key=lambda s: tuple(map(int,s.replace(' ','')))
def run(P,w,verbose=0):
    t=lead(w-1);C=t//3**D;u=cleaned(t%3**D).pop();N=collections.Counter();h=Fr(0)
    for f,p in P.items():
        g=f
        if g=='NUM':
            if w==64543873018: 
                for s in ("000101101101","001101101101","011101101101"): N[key(s)]+=p/3
            else: N['NUM?']+=p
            continue
        if isinstance(g,str): N[g]+=p;continue
        for _ in range(C):
            r=send('A',g)
            if r is None: g=None;break
            g=r[0]
        if g is None: h+=p;continue
        x=cyc2(dig(u,R)+g)
        if x and isinstance(x[0],str): h+=p;print('  ',x,'from',words(list(f)),'prob',p);continue
        if x is None: 
            N['NUM' if w==64543873017 else 'OPEN%d'%w]+=p;print('   nonperiodic from',words(list(f)));continue
        o,st,pads=x;
        if pads: print("   padded",words(list(f)))
        c=o[st:]
        for y in c:N[y]+=p/len(c)
    print(w,'C',C,'halt',float(h),'states',len(N),{k:float(v) for k,v in N.items() if isinstance(k,str)},flush=True)
    return N
if __name__=="__main__":
    P={tuple(b12(pk[i])):Fr(1,9) for i in range(9)}
    for w in range(64543873016,64543873026): P=run(P,w)
