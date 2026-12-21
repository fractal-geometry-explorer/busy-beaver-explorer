import model, itertools, random
from collections import Counter, defaultdict
def size(l,Y):
    Y=list(Y)
    while Y and Y[-1]==0: Y.pop()
    return l+sum(y+1 for y in Y) if Y else l
E=defaultdict(Counter)
orig=model.M
def M(q,t,l,Y):
    r=orig(q,t,l,Y)
    if isinstance(r,tuple) and r[0]!='?':
        e=size(r[1],r[2])-(t+1)-size(l,Y)
        E[(q,t,min(l,3))][e]+=1
    return r
model.M=M
rnd=random.Random(9)
for i in range(30000):
    T=[rnd.choice([0,1,1,2,2,2,3,4,5,7]) for _ in range(rnd.randint(0,14))]
    while T and T[-1]==0: T.pop()
    M('B',2,2,T)
for k in sorted(E): print(k, sorted(E[k].items()))
