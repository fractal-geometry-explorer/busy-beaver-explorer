import random,re,sys
from emap import E
from collections import Counter
random.seed(int(sys.argv[2]))
C=Counter()
PIECES=sys.argv[4].split(",")
L=re.compile(sys.argv[1])
for i in range(int(sys.argv[3])):
    T="0"+"".join(random.choice(PIECES) for _ in range(random.randint(0,25)))
    for k in range(6):
        r=E(T)
        if len(r)<3 or not isinstance(r[0],list): C["FAIL"]+=1; print("FAIL",T,r); break
        T=r[1]
        if not L.fullmatch(T):
            m=re.match(r"0(0|10)*",T); C[T[m.end():m.end()+8] if m else T[:10]]+=1
print(C.most_common(30))
