import sys, pickle, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlaws import FastModel, MACHINES, fmt, split, END, regular
M=FastModel(MACHINES[0])
seen=pickle.load(open('seen300k.pkl','rb'))
pred=collections.defaultdict(set)
for t in seen:
    U=M.G(t)
    if isinstance(U,str): continue
    for y in (0,1):
        n=split(U,y)
        if n in seen: pred[n].add((t,y))
has=lambda t: any(x==(1,0) for x in t)
c=0
for t in seen:
    if has(t) and not any(has(p) for p,y in pred[t]) and pred[t]:
        p,y=next(iter(pred[t]))
        U=M.G(t)
        print('CREATE', fmt(p), '=>', fmt(t), '  next:', fmt(U) if not isinstance(U,str) else U)
        c+=1
        if c>25: break
