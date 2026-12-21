# collect genuine phase events with full stacks: (input, output)
import random, sys, pickle
from tab import run
from canon import canon
random.seed(int(sys.argv[1])); N=int(sys.argv[2])
def lev():
    k=random.random()
    n=2 if k<0.45 else 0 if k<0.6 else random.randint(3,10)
    m=random.choice([0,1,2,3,4,5,6,7,8,9,11,14,20,33]) if random.random()<0.85 else random.randint(0,60)
    return (n,m)
act=[]
for _ in range(N):
    s=[(0,0)]+[(2,random.choice([0,1,2,3,4,5,6,7,9,12,20]))for _ in range(random.randint(1,6))]+[lev() for _ in range(random.randint(0,6))]
    act.append((canon(s),[]))
E=[]
for it in range(80):
    out=run(act); nxt=[]
    for c,o in zip(act,out):
        if isinstance(o,str): continue
        if c[1]: E.append((c,o))
        if o[1]: nxt.append(o)
    act=nxt
    if not act: break
pickle.dump(E,open(f'pev_{sys.argv[1]}.pkl','wb')); print(len(E))
