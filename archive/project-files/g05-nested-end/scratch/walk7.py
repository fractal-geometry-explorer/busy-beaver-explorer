import random,sys,re
from emap import E
from stok import stoks,unt
def fnext(f,A):
    s=list(A)
    while s and s[-1]==1: s.pop()
    if not s: return 1-f
    return 1 if s[-1]==0 else 0
def head(S):
    t=S.split()
    return re.sub(r"\d+",lambda m: m.group(0) if int(m.group(0))<=2 else "b%d"%(int(m.group(0))%3)," ".join(t[:3]))
random.seed(3); shown=0
for w in range(400):
    S="D0 o"; f=0; hist=[]
    for k in range(300):
        if f==0 and random.random()<0.3:
            hist.append("NEST at "+S[:90]); 
            S=stoks(unt("D1 o A1 "+" ".join("D%d"%(3*random.choice([0,0,0,1,2])+2) for _ in range(random.randint(0,3)))+" "+S)); f=1
        r=E("0"+unt(S))
        if len(r)<3 or not isinstance(r[0],list):
            nh=[h[8:] for h in hist if h.startswith("NEST")]
            if all(re.match(r"^(D0 o|D1 |Db1 |D1$|Db1$|D4 |D7 )",x) for x in nh):
                for h in hist[-25:]: print("  ",h)
                print("HALT",S[:90]); print(); shown+=1
            break
        f=fnext(f,r[0]); S=stoks(r[1][1:]); hist.append("E %s f=%d  %s"%(r[0],f,S[:90]))
        if len(S)>4000: break
    if shown>=2: break
