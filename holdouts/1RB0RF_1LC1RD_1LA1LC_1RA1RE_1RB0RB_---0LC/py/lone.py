"""What happens to a single 1 that the move 110 makes, when few runs are left of the head (README.md, "What has to happen before a halt").

    python3 lone.py

Prints, for the length l of the last run and the number r of runs left of it, how many blanks stand before the single 1 when the head
meets it (1 is the halt), and an example of a halt."""
# left: leftmost 3e, others 3k+2, last 3t+1 (or last alone 3t+2). right: g blanks, 1, then unknown. outcome: gap class when lone 1 is met
import itertools
from collections import Counter,defaultdict
class Unk(Exception): pass
def go(a,l,g,maxops=20000):
    a=list(a); R=[None,0,1]+[0]*g   # lone 1, one known blank, then unknown
    pop=lambda: a.pop() if a else 0
    ev=0
    for t in range(maxops):
        if len(R)<=3:
            # head meets lone 1 : remaining gap = len(R)-2 (if lone still there)
            if len(R)>=2 and R[1]==0:
                if len(R)==2: return 'passed',ev
                gap=len(R)-3 if len(R)>=3 and R[2]==1 else None
                if gap==0: return 0,ev
                return 'passed',ev
        if len(R)==4 and R[2]==1 and R[1]==0: return 1,ev   # one blank, lone: 010 halt
        if len(R)==5 and R[2]==1 and R[3]==0 and R[4]==0: return 2,ev
        w=(R.pop(),R.pop(),R.pop())
        if w in((0,0,0),(1,0,0)):
            if len(a)<2: ev+=1
            k=pop();m=pop();R+=[1]*(l+3)+[0]*k;l=m+2
        elif w==(0,1,1):
            if not a: ev+=1
            R+=[0]*(l+2);l=pop()+2
        elif w==(1,1,0):
            if not a: ev+=1
            R+=[1]+[0]*(l+1);l=pop()+2
        elif w in((0,0,1),(1,0,1)): l+=3
        elif w==(1,1,1): a.append(l+1);l=1
        else: return 'inner halt',ev
    return 'long',ev
# the lone 1 is made by 110 with last run l0: afterwards last = popped+2, gap l0+1
C=defaultdict(Counter); ex={}
for l0 in (1,4,7,10,13,16,19,22):
    for r in range(0,5):
        for ks in itertools.product(range(5 if r>3 else 8),repeat=r):
            if r==0: a=[];l=0+2
            else:
                a=[3*(ks[0]+1)]+[3*k+2 for k in ks[1:]]
                l=a.pop()+2
            o,ev=go(a,l,l0+1)
            C[(l0,r)][o]+=1
            if o==1: ex.setdefault((l0,r),(a,l))
for k,v in sorted(C.items()): print(k,dict(v),ex.get(k,''))
