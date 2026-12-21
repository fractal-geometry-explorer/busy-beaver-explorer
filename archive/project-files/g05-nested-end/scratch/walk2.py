import random,sys,re
from emap import E
from stok import stoks,unt
random.seed(int(sys.argv[1]))
shown=0
for w in range(2000):
    S="D0 o"; odd=True; hist=[]
    for k in range(200):
        if odd and random.random()<0.25:
            S=stoks(unt("D1 o A1 "+" ".join("D%d"%(3*random.choice([0,0,0,1,2])+2) for _ in range(random.randint(0,3)))+" "+S))
            hist.append(("NEST",S))
        Sx=unt(S)
        if "0011" in Sx:
            for h in hist[-8:]: print("   ",h[0],h[1][:110])
            print("BAD",S[:110]); print(); shown+=1; break
        r=E("0"+Sx)
        odd=r[0][-1]%2==1
        S=stoks(r[1][1:]); hist.append((str(r[0]),S))
    if shown>=3: break
