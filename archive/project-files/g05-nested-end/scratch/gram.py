import re,random,sys
from emap import E
from stok import stoks,unt
from collections import Counter
W=r"D(?:2|5|8|11|14|17|20|23|26|29)"
def n3(r): return "D(?:%s)"%"|".join(str(3*k+r) for k in range(12))
HEAD=[n3(1), n3(0)+"(?<!D0)", r"D1 o A\d+"]
END=r"(?:D0 o|D1 o|A1 o)"
def mk(heads):
    H="(?:%s)"%"|".join(heads)
    return re.compile(r"^(?:%s )?(?:%s )*(?:%s (?:%s )*)*%s$"%(H,W,H,W,END))
EXTRA=[]
def G(): return mk(HEAD+EXTRA)
def rword(): return "D%d"%(3*random.choice([0,0,0,1,2,3])+2)
def rhead():
    c=random.random()
    if c<0.35: return "D%d"%(3*random.randint(0,3)+1)
    if c<0.6: return "D%d"%(3*random.randint(0,3)+3)
    return "D1 o A%d"%random.randint(1,9)
def rS():
    parts=[]
    for lev in range(random.randint(1,4)):
        parts.append(rhead()); parts+= [rword() for _ in range(random.randint(0,4))]
    parts.append(random.choice(["D0 o","D0 o","D1 o","A1 o"]))
    return " ".join(parts)
random.seed(int(sys.argv[1])); C=Counter(); bad=Counter()
g=G()
for it in range(int(sys.argv[2])):
    S=rS()
    assert g.match(S),S
    for k in range(60):
        if random.random()<0.15:
            S="D1 o A1 "+" ".join(rword() for _ in range(random.randint(0,3)))+" "+S
            S=" ".join(S.split())
            # merge: prepend may glue? recompute tokens from string
            S=stoks(unt(S))
        r=E("0"+unt(S))
        if len(r)<3 or not isinstance(r[0],list): C["FAIL"]+=1; print("FAIL",S,r); break
        S=stoks(r[1][1:])
        if not g.match(S):
            C["nomatch"]+=1
            key=" ".join(S.split()[:4])
            bad[re.sub(r"\d+","#",key)]+=1
            if bad[re.sub(r"\d+","#",key)]<=2: print("NOMATCH",S[:100])
            break
        C["ok"]+=1
        if S in ("D0 o",): break
print(C); print(bad.most_common(20))
