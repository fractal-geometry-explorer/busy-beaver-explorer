import random,sys,re
from emap import E
from stok import stoks,unt
from collections import Counter
random.seed(int(sys.argv[1]))
C=Counter(); P=Counter()
def ab(S,K=4):
    t=S.split()[:K]
    return " ".join(re.sub(r"(\d+)",lambda m: m.group(1) if int(m.group(1))<=4 else "b%d"%(int(m.group(1))%3),x) for x in t)
for w in range(int(sys.argv[2])):
    S="D0 o"; odd=True
    for k in range(int(sys.argv[3])):
        if odd and random.random()<0.25:
            S=stoks(unt("D1 o A1 "+" ".join("D%d"%(3*random.choice([0,0,0,1,2])+2) for _ in range(random.randint(0,5)))+" "+S))
            C["nest"]+=1
        Sx=unt(S)
        if "0011" in Sx[:-1] or Sx.endswith("0011"): C["bad0011"]+=1; print("BAD",S); break
        r=E("0"+Sx)
        if len(r)<3 or not isinstance(r[0],list): C["FAIL"]+=1; print("FAIL",S,r); break
        odd=r[0][-1]%2==1
        S=stoks(r[1][1:]); P[ab(S)]+=1; C["E"]+=1
print(C); print(len(P))
for k,c in P.most_common(60): print(c,k)
