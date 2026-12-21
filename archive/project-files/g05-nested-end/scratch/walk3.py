import random,sys,re
from emap import E
from stok import stoks,unt
from collections import Counter
random.seed(int(sys.argv[1])); C=Counter(); shown=0
for w in range(int(sys.argv[2])):
    S="D0 o"; odd=True; hist=[]
    for k in range(int(sys.argv[3])):
        if odd and random.random()<float(sys.argv[4]):
            S=stoks(unt("D1 o A1 "+" ".join("D%d"%(3*random.choice([0,0,0,1,2])+2) for _ in range(random.randint(0,3)))+" "+S))
            hist.append(("NEST",S)); C["nest"]+=1
        r=E("0"+unt(S))
        if len(r)<3 or not isinstance(r[0],list):
            C["HALT"]+=1
            if shown<3:
                for h in hist[-6:]: print("   ",h[0],h[1][:100])
                print("HALT on",S[:100],r); print(); shown+=1
            break
        odd=r[0][-1]%2==1
        S=stoks(r[1][1:]); hist.append((str(r[0]),S)); C["E"]+=1
        if len(S)>3000: break
print(C)
