import itertools
from collections import Counter
from bex import T, blocks
def at6(tail):
    tape=[0,1]*4+[1,1]+tail+[0]*60; h=8; s='B'; seenB=False
    for n in range(10**6):
        k=(s,tape[h])
        if k not in T: return None
        w,d,s2=T[k]; tape[h]=w; h+=d; s=s2
        if h==7 and s=='B': seenB=True
        if seenB and h==6 and s=='A': return tape[6:]
        if h<0: return None
C=Counter(); hits=[]
for nb in range(0,8):
    for bl in itertools.product(range(0,5),repeat=nb):
        tail=[]
        for b in bl: tail+=[0]+[1]*b
        r=at6(tail)
        if r:
            Y=blocks(r); C[tuple(Y[:3])]+=1
            if Y[:3]==[2,2,2] or Y[:1]==[2]: hits.append(bl)
print(sorted(C.items(), key=lambda x:-x[1])[:15]); print('hits', hits[:5])
