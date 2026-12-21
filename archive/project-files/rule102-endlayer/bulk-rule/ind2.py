import random,sys,collections
sys.path.insert(0,'/home/user/repo/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlaws import FastModel
from endlayer import MACHINES,fmt,split,END,regular
M=FastModel(MACHINES[0])
R=random.Random(int(sys.argv[2])); RULES=sys.argv[3].split(',')
ev=lambda x:x[1]==3 and x[0]%2==0
def viol(t):
    out=[]
    for i,(a,b) in enumerate(zip(t,t[1:])):
        if 'eS' in RULES and ev(a) and b==(3,2): out.append('eS')
        if 'S1' in RULES and b==(3,2) and a!=(1,3): out.append('S1')
        if 'Te' in RULES and a==(3,0) and not ev(b) and b[1]!=END: out.append('Te')
        if 'So' in RULES and a==(3,2) and not regular(b) and b[1]!=END: out.append('So')
    for i in range(len(t)-2):
        a,b,c=t[i],t[i+1],t[i+2]
        if 'S1w' in RULES and c==(3,2) and b!=(1,3) and (ev(a) or a==(3,0)): out.append('S1w')
    if 'S1w' in RULES and len(t)>1 and t[1]==(3,2) and t[0]!=(1,3): out.append('S1w-front')
    return out
toks=[(m,3) for m in range(1,12)]+[(3,0),(3,2)]*3
ends=[(m,END) for m in (1,2,3,4,5)]
st=collections.Counter(); ex=collections.defaultdict(list)
n0=0
while n0<int(sys.argv[1]):
    n=R.randrange(1,12)
    t=tuple(R.choice(toks) for _ in range(n))+(R.choice(ends),)
    if viol(t): continue
    n0+=1
    U=M.G(t)
    if isinstance(U,str): st[U]+=1; continue
    for y in (0,1):
        u=split(U,y); v=viol(u)
        for k in set(v):
            st[k]+=1
            if len(ex[k])<6: ex[k].append(fmt(t)+'  ->  '+fmt(u))
        if not v: st['ok']+=1
print(st)
for k in ex: print(k); print('\n'.join('   '+e for e in ex[k]))
