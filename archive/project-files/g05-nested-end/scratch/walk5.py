import random,sys,re
from emap import E
from stok import stoks,unt
from collections import Counter
random.seed(int(sys.argv[1])); C=Counter(); shown=0; K=Counter()
def fnext(f,A):
    s=list(A)
    while s and s[-1]==1: s.pop()
    if not s: return 1-f
    return 1 if s[-1]==0 else 0
for w in range(int(sys.argv[2])):
    S="D0 o"; f=0; hist=[]
    for k in range(int(sys.argv[3])):
        if f==0 and random.random()<float(sys.argv[4]):
            K[" ".join(S.split()[:2])]+=1
            S=stoks(unt("D1 o A1 "+" ".join("D%d"%(3*random.choice([0,0,0,1,2])+2) for _ in range(random.randint(0,3)))+" "+S))
            hist.append(("NEST",S)); C["nest"]+=1; f=1
        r=E("0"+unt(S))
        if len(r)<3 or not isinstance(r[0],list):
            C["HALT"]+=1
            if shown<3:
                for h in hist[-6:]: print("   ",h[0],h[1][:100])
                print("HALT on",S[:100],r); print(); shown+=1
            break
        f=fnext(f,r[0])
        S=stoks(r[1][1:]); hist.append((str(r[0])+" f=%d"%f,S)); C["E"]+=1
        if len(S)>4000: break
print(C)
print([ (re.sub(r"\d+","#",k),c) for k,c in K.most_common(25)])
