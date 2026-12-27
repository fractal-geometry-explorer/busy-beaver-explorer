# python3 levels.py [VISITS] : passes (rules pass, pass') per nesting level of the call tree, averaged over the visits of the right
# end that make a pass at the top (every second one), and how many of the three inner calls of a top pass pass in turn.
import sys
from collections import Counter
from calls import full
def count(t,d,C):
    if isinstance(t,str): return
    if t[0].startswith('Z') or t[0]=='O': count(t[1],d,C); return
    C[d]+=1
    for x in t[1:]: count(x,d+1,C)
def passes(x):
    while isinstance(x,tuple) and (x[0].startswith('Z') or x[0]=='O'): x=x[1]
    return isinstance(x,tuple) and x[0] in ('P',"P'")
N=int(sys.argv[1]) if len(sys.argv)>1 else 4000
Z=[];C=Counter();S=Counter();n=0
for visit in range(N):
    e,Y,t=full(Z)
    if visit>1000 and visit%2==1:
        count(t,0,C);n+=1
        top=t
        while top[0].startswith('Z') or top[0]=='O': top=top[1]
        S[''.join('p' if passes(x) else '.' for x in top[1:])]+=1
    Z=[0]+Y
print(n,'visits; inner calls of the top pass that pass:',dict(S))
print('passes per visit at nesting level:',' '.join('%d:%.3f'%(d,C[d]/n) for d in sorted(C) if d%5==0 or d<5))
