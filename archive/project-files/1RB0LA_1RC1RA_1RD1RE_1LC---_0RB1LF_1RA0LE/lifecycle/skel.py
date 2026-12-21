import sys
from charge import *
from collections import Counter
def gen_b(b): return b%4==2
def gen_ch(k,z): return k%2==1 and k>=3 and z is not None and z%4==2
def skel(typ,L,C,G,R,cap=3):
    out=[]; run=0
    def flush():
        nonlocal run
        if run: out.append('.%s'%(run if run<cap else '+')); run=0
    for b,_ in L:
        if gen_b(b): run+=1
        else: flush(); out.append('B%d'%b)
    flush()
    out.append('|%s c%d%s|'%(typ,C[0],'' if typ=='S' else ' g%s'%G[0]))
    for k,_,z,_ in reversed(R):
        if gen_ch(k,z): run+=1
        else: flush(); out.append('%d.%s'%(k,'$' if z is None else z))
    flush()
    return ' '.join(out)
if __name__=='__main__':
    T=int(float(sys.argv[1])); every=int(sys.argv[2])
    typ,L,C,G,R,W=init()
    while W.steps<T:
        W.n+=1
        typ=step(typ,L,C,G,R,W); W.steps+=W.cost
        if W.n%every==0: print(W.steps, skel(typ,L,C,G,R,cap=1000))
