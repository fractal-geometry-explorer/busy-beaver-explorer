import random,re,sys
from emap import E
from collections import Counter
random.seed(2)
C=Counter(); bad=0
pieces=sys.argv[1].split(",")
for i in range(int(sys.argv[2])):
    T="0"+"".join(random.choice(pieces) for _ in range(random.randint(0,25)))
    r=E(T)
    if len(r)<3 or not isinstance(r[0],list):
        C[str(r[0])]+=1
        if bad<8: print("T=",T,r); bad+=1
    else:
        C["ok"]+=1
        if not re.fullmatch("0(0|10|%s)*"%"|".join(pieces),r[1]+"0"*0) and not re.fullmatch("0(0|10)*1?",r[1]): C["newlang"]+=1; 
print(C)
