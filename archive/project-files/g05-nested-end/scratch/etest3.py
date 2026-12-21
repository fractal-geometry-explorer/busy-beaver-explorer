import random,re,sys
from emap import E
from collections import Counter
random.seed(int(sys.argv[1]))
C=Counter()
Lre=re.compile(r"(0|10)*(00010110(0|10)*)*1")
def W(n): return "".join(random.choice(["0","10"]) for _ in range(n))
for i in range(int(sys.argv[2])):
    k=random.randint(0,int(sys.argv[3]))
    T="0"+W(random.randint(0,12))
    for _ in range(k): T+="00010110"+W(random.randint(0,12))
    T+="1"
    T0=T
    for it in range(400):
        r=E(T)
        if len(r)<3 or not isinstance(r[0],list): C["FAIL"]+=1; print("FAIL",T0,T,r); break
        T=r[1]
        if not Lre.fullmatch(T): C["OUT"]+=1; print("OUT",T0,T); break
        if T=="0001": C["done"]+=1; break
    else: C["notdone"]+=1
print(C)
