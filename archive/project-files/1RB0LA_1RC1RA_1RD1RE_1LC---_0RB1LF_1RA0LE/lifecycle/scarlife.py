# Follow each interior scar (lone 1 with finite gap) from birth to dissolution, with the charges left of it.
import sys
from charge import *
T=int(float(sys.argv[1]))
typ,L,C,G,R,W=init()
def show(typ,L,C,G,R):
    s=[]
    for b,cid in L[-4:]: s.append('B%d%s'%(b,'*' if cid else ''))
    s.append('|%s c%d%s %s|'%(typ,C[0],'*' if C[1] else '','' if typ=='S' else 'g%s%s'%(G[0],'*' if G[1] else '')))
    for k,ck,z,cz in reversed(R):
        s.append('%d%s.%s%s'%(k,'*' if ck else '','$' if z is None else z,'*' if cz else ''))
    return ' '.join(s)
active=False; lines=0
while W.steps<T:
    W.n+=1
    typ=step(typ,L,C,G,R,W); W.steps+=W.cost
    sc=any(k==1 and z is not None for k,_,z,_ in R)
    if sc and not active: print('--- scar born at step',W.steps); active=True; lines=0
    if active:
        if lines<60: print('  ',show(typ,L,C,G,R)); lines+=1
        if not sc: print('--- scar gone at step',W.steps); active=False
