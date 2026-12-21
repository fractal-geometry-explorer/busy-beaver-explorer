from explore import *
import random
R={(0,0):0,(0,1):1,(1,1):2,(1,0):3,(2,0):3,(3,0):4,(3,1):1,(4,0):5,(4,1):1,(5,0):4}
AR,st=windowed2(R,6,1)
inw={(p,x):q for (q,x,p) in AR.edges}
def state(cells_near_first):
    q=0
    for x in reversed(cells_near_first):
        q=inw.get((q,x))
        if q is None: return None
    return q
s=[1,1,0,0,1,1,0,1,0,0,1]
q=state(s); print(st[q])
for x,q2 in AR.pops(q): print("pop",x,st[q2])
print(st[state(s[1:])])
