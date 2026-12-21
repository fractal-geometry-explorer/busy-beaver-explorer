import random,sys,re
from emap import E
from stok import stoks,unt
random.seed(1)
K=int(sys.argv[1]) if len(sys.argv)>1 else 3
def cls(n): return str(n) if n<=4 else "b%d"%(n%3)
def inst(c):
    if c[0]=="b": return random.choice([n for n in range(5,15) if n%3==int(c[1])])
    return int(c)
def abstok(t):
    if t=="o": return "o"
    return t[0]+cls(int(t[1:]))
def concr(at):
    if at=="o": return "o"
    return at[0]+str(inst(at[1:]))
SIGMA=set(["D2","Db2"])   # tail tokens
END=["D0","o"]
ENDS=set([("D0","o")])
def sample_tail(n):
    s=sorted(SIGMA)
    return [concr(random.choice(s)) for _ in range(n)]
def absS(toks):
    # toks: concrete token list ending with END; returns (prefix tuple, tail tokens abstract list)
    end=tuple(abstok(t) for t in toks[-2:]); body=toks[:-2]
    pre=tuple(abstok(t) for t in body[:K]); tail=[abstok(t) for t in body[K:]]
    return pre,tail,end
states={}; frontier=[]
def add(pre):
    if pre not in states: states[pre]=set(); frontier.append(pre)
# initial: outer P (S = END), X forms with words, Y forms
add(((),("D0","o")))
add((("D1","o","A1"),("D0","o")))
add((("D2",),("D0","o")))
newsig=True
while frontier or newsig:
    newsig=False
    while frontier:
        pre=frontier.pop()
        for trial in range(40):
            pr,en=pre
            toks=[concr(t) for t in pr]+(sample_tail(random.randint(0,4)) if len(pr)==K else [])+[concr(t) for t in en]
            S=unt(" ".join(toks))
            r=E("0"+S)
            if len(r)<3 or not isinstance(r[0],list):
                print("FAIL",pre," ".join(toks),r); sys.exit()
            S2=r[1][1:]
            toks2=stoks(S2).split()
            if toks2[-1]!="o": print("BADEND",pre,toks,toks2); sys.exit()
            p2,tail2,e2=absS(toks2)
            if len(p2)<K and tail2: print("??")
            p2=(p2,e2)
            for t in tail2:
                if t not in SIGMA: SIGMA.add(t); newsig=True; print("sigma+",t,"from",pre,"->",p2)
            states[pre].add(p2); add(p2)
    if newsig:
        for p in list(states): frontier.append(p)
        newsig=False
        if len(states)>3000: print("too many"); break
print("states",len(states),"sigma",sorted(SIGMA))
for p in sorted(states,key=lambda x:(len(x[0]),x)): print(" ".join(p[0])+" .. "+" ".join(p[1]),"->",sorted(" ".join(q[0])+" .. "+" ".join(q[1]) for q in states[p]))
