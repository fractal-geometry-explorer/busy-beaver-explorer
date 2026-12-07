# Mean number of depth-g ancestors (round map inverse) of halting states vs generic states.
import random, sys
sys.setrecursionlimit(10000)
def preds(x,c):
    out=[]
    if x%3==0 and x>=3 and c>=2:
        x0=x//3-1; out.append((x0,c-2+2*x0))
    if c%3==2 and c>=8: b=(c-8)//3; out.append((x+b+2,2*b+1))
    if c%3==2 and c>=5: b=(c-5)//3; out.append((x+b+2,2*b))
    return out
def count(st,g):
    lvl=[st]; res=[]
    for i in range(g):
        lvl=[p for s in lvl for p in preds(*s)]; res.append(len(lvl))
    return res
G=int(sys.argv[1]); N=int(sys.argv[2]); S=int(sys.argv[3])
random.seed(1)
def avg(gen):
    tot=[0]*G
    for _ in range(N):
        r=count(gen(),G); tot=[a+b for a,b in zip(tot,r)]
    return [t/N for t in tot]
def gen_generic():
    x=random.randrange(S); return (x,S-x)
def gen_H():
    x=random.randrange(S//3-1000,S//3+1000)
    return (x,2*x-2+random.randrange(2))
def gen_near(r):
    def g():
        x=random.randrange(S//3-1000,S//3+1000); return (x,2*x-2+r)
    return g
print("generic",["%.2f"%v for v in avg(gen_generic)])
print("H      ",["%.2f"%v for v in avg(gen_H)])
for r in (-3,-2,-1,2,3,4):
    print("d=%2d   "%r,["%.2f"%v for v in avg(gen_near(r))])
