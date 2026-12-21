import random,sys,re
from emap import E
from stok import stoks,unt
from collections import Counter,defaultdict
random.seed(int(sys.argv[1])); C=Counter(); ex={}
def nestable(S):
    t=S.split()
    if t==["D0","o"]: return True
    m=re.fullmatch(r"D(\d+)",t[0])
    return bool(m) and int(m.group(1))%3==1 and not (t[1:2]==["o"])
def a(x): return re.sub(r"\d+",lambda m: m.group(0) if int(m.group(0))<=2 else "b%d"%(int(m.group(0))%3),x)
def isword(t): return re.fullmatch(r"D\d+",t) and int(t[1:])%3==2
for w in range(int(sys.argv[2])):
    S="D0 o"; odd=True
    for k in range(int(sys.argv[3])):
        if odd and nestable(S) and random.random()<0.3:
            S=stoks(unt("D1 o A1 "+" ".join("D%d"%(3*random.choice([0,0,0,1,2])+2) for _ in range(random.randint(0,3)))+" "+S))
        r=E("0"+unt(S))
        odd=r[0][-1]%2==1
        S2=stoks(r[1][1:])
        t1=S.split(); t2=S2.split()
        # common suffix
        i=0
        while i<min(len(t1),len(t2)) and t1[-1-i]==t2[-1-i]: i+=1
        c1=t1[:len(t1)-i]; c2=t2[:len(t2)-i]
        # compress words rebuilt: leading words in c1
        j=0
        while j<len(c1)-1 and isword(c1[j]): j+=1
        key=("W* " if j>0 else "")+" ".join(a(x) for x in c1[j:])+"  =>  "+" ".join(a(x) for x in c2)
        C[key]+=1; ex.setdefault(key,(S[:80],r[0]))
        S=S2
        if len(S)>4000: break
print(len(C))
for k,c in sorted(C.items(),key=lambda x:-x[1]): print(c,k,"   e.g.",ex[k])
