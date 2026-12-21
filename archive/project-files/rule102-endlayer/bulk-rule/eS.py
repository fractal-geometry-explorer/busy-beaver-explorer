import random,sys,collections
sys.path.insert(0,'/home/user/repo/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlaws import FastModel
from endlayer import MACHINES,fmt,split,END,regular
M=FastModel(MACHINES[0])
R=random.Random(int(sys.argv[2]))
ev=lambda x:x[1]==3 and x[0]%2==0
def eS(t): return any(ev(a) and b==(3,2) for a,b in zip(t,t[1:]))
toks=[(m,3) for m in range(1,12)]+[(3,0),(3,2)]*3
ends=[(m,END) for m in (1,2,3,4,5)]
st=collections.Counter(); ex=[]
for _ in range(int(sys.argv[1])):
    n=R.randrange(1,12)
    t=tuple(R.choice(toks) for _ in range(n))+(R.choice(ends),)
    if eS(t): continue
    U=M.G(t)
    if isinstance(U,str): st[U]+=1; continue
    for y in (0,1):
        u=split(U,y)
        if eS(u): st['VIOL']+=1; ex.append(fmt(t)+'  ->  '+fmt(u))
        else: st['ok']+=1
print(st); print('\n'.join(ex[:15]))
