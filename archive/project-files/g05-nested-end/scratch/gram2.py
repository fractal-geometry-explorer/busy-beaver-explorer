import re,random,sys
from emap import E
from stok import stoks,unt
from collections import Counter
def cls(n): return str(n) if n<=4 else "b%d"%(n%3)
def abst(tok):
    m=re.fullmatch(r"([DHAZ])(\d+)",tok)
    return m.group(1)+cls(int(m.group(2))) if m else tok
def inst(at):
    m=re.fullmatch(r"([DHAZ])(b?)(\d+)",at)
    if not m: return at
    if m.group(2): return m.group(1)+str(random.choice([n for n in range(5,17) if n%3==int(m.group(3))]))
    return at
def isword(t): 
    m=re.fullmatch(r"D(\d+)",t); return bool(m) and int(m.group(1))%3==2
BOTTOMS={("D0","o"),("D1","o"),("A1","o")}
PRE={("D1",),("D4",),("Db1",),("D1","o","A1"),("D1","o","A4"),("D1","o","Ab1")}
def parse_rest(toks):
    # toks: list concrete; must be (pre W*)* bottom-ish ; bottom = pre? W* end or end-only
    # returns True if parseable
    n=len(toks)
    # dynamic programming over positions
    from functools import lru_cache
    absl=[abst(t) for t in toks]
    @lru_cache(None)
    def ok(i):
        # at level start
        if tuple(absl[i:]) in BOTTOMS: return True
        for p in PRE:
            L=len(p)
            if tuple(absl[i:i+L])==p:
                j=i+L
                while True:
                    if tuple(absl[j:])==("D0","o"): return True
                    if ok(j): return True
                    if j<n and isword(toks[j]): j+=1
                    else: break
        return False
    return ok(0)
def gen():
    toks=[]
    for lev in range(random.randint(0,3)):
        toks+= [inst(t) for t in random.choice(sorted(PRE))]
        toks+= ["D%d"%(3*random.choice([0,0,1,2])+2) for _ in range(random.randint(0,3))]
    b=random.choice(sorted(BOTTOMS)+[("pre",)]*3)
    if b==("pre",):
        toks+= [inst(t) for t in random.choice(sorted(PRE))]+["D%d"%(3*random.choice([0,1])+2) for _ in range(random.randint(0,2))]+["D0","o"]
    else: toks+=list(b)
    return toks
random.seed(int(sys.argv[1])); C=Counter(); newp=Counter()
for rnd in range(int(sys.argv[2])):
    added=False
    for it in range(int(sys.argv[3])):
        toks=gen()
        S=" ".join(toks)
        assert parse_rest(toks),S
        for k in range(40):
            if random.random()<0.15:
                S="D1 o A1 "+" ".join("D%d"%(3*random.choice([0,0,1])+2) for _ in range(random.randint(0,3)))+" "+S
                S=stoks(unt(S))
            r=E("0"+unt(S))
            if len(r)<3 or not isinstance(r[0],list): C["FAIL"]+=1; print("FAIL",S,r); sys.exit()
            S=stoks(r[1][1:]); t2=S.split()
            if parse_rest(t2): C["ok"]+=1; continue
            # find shortest prefix p such that rest parses
            for L in range(1,len(t2)):
                if parse_rest(t2[L:]) or tuple(abst(x) for x in t2[L:]) in BOTTOMS:
                    p=tuple(abst(x) for x in t2[:L])
                    if p not in PRE:
                        PRE.add(p); added=True; print("new prefix",p,"   from",S[:90]); 
                    break
            else:
                ab=tuple(abst(x) for x in t2)
                BOTTOMS.add(ab); added=True; print("new bottom",ab)
            break
    print("round",rnd,C, "PRE",len(PRE),"BOT",len(BOTTOMS)); sys.stdout.flush()
    if not added: print("CLOSED"); break
print(sorted(PRE)); print(sorted(BOTTOMS))
