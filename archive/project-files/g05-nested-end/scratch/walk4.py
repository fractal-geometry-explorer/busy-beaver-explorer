import random,sys,re
from emap import E
from stok import stoks,unt
from collections import Counter
random.seed(int(sys.argv[1])); C=Counter(); shown=0; heads=Counter()
def nestable(S):
    t=S.split()
    if t==["D0","o"]: return True
    m=re.fullmatch(r"D(\d+)",t[0])
    return bool(m) and int(m.group(1))%3==1 and not (t[1:2]==["o"])
for w in range(int(sys.argv[2])):
    S="D0 o"; odd=True; hist=[]
    for k in range(int(sys.argv[3])):
        if odd and nestable(S) and random.random()<float(sys.argv[4]):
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
        heads[re.sub(r"\d+",lambda m: m.group(0) if int(m.group(0))<=2 else "b%d"%(int(m.group(0))%3)," ".join(S.split()[:3]))]+=1
        if len(S)>4000: break
print(C); print(len(heads)); print(heads.most_common(40))
