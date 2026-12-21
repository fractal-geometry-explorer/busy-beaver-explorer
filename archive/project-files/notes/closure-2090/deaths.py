import sys; sys.path.insert(0,'.'); sys.path.insert(0,'/home/user/work/fs')
import msim
from msim import *
from glue import ischeck_sym
from fgram import stack
from collections import Counter
s=Sim(); N=float(sys.argv[1])
def big(c):
    L,R=norm(c); st,tail=stack(L[-200:])
    return [(j,a,b) for sep,j,a,b in st if (j>=10 or a>=10)][-4:], st
prev=None; deltas=Counter(); ex={}
while s.steps<N:
    c=s.c
    if ischeck_sym(c):
        kind='ABCDEF'[c.state]
        if jump(s):
            after,_=big(s.c)
            if prev is not None and len(prev)>=2 and prev[-1][1]==0 and after:
                # did the frame below the dead top become top?
                P=prev[-2]; T=after[-1]
                if T[0]>=P[0] and abs(T[0]-P[0])<20 and P[2] is not None and T[2] is not None:
                    d=(T[0]-P[0], P[1]-T[1], T[2]-P[2], 'dead j=%d b=%d'%(prev[-1][0]%1, 0))
                    key=(T[0]-P[0],)
                    deltas[(T[0]-P[0], T[2]-P[2]-3*(T[0]-P[0]))]+=1
                    ex.setdefault((T[0]-P[0], T[2]-P[2]-3*(T[0]-P[0])),(prev[-2:],after[-1:]))
            prev=after
            continue
    s.move()
print(deltas.most_common(10))
for k,v in list(ex.items())[:6]: print(k,v)
