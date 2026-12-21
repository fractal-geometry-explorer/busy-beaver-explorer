import random,sys
from tm import *
from collections import Counter
C=Counter(); ex={}
random.seed(1)
def hook(s,n):
    w=show(s.t,s.p,s.st,s.p-7,s.p+8)
    C[w]+=1; ex.setdefault(w,(s.n+n))
    return False
for trial in range(200):
    j=random.randint(0,3); m=random.randint(1,12)
    ds=[1]+[random.choice([1,1,1,3,5,7]) for _ in range(m-1)]
    t,p,st=build(6*j+6,ds)
    tp=Tape(t,p,st); res=tp.run(300000,hook)
    if res=="HALT": print("HALT",j,ds)
for w,c in C.most_common(): print(c,w)
