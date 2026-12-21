import sys, collections, pickle
sys.path.insert(0,'/home/user/repo/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlayer import *
from endlaws import FastModel
mi=int(sys.argv[2]) if len(sys.argv)>2 else 0
machine=MACHINES[mi]; steps=int(float(sys.argv[1]))
M=FastModel(machine)
a,b=SLOTS[machine]
rows=[r for r in endtails(machine,steps) if len(r)==3]
seq=[]
for k0,s0,c0 in rows:
    if s0 not in (a,b): seq.append(None); continue
    t0=toks(c0); i=0 if s0==a else 1
    if i==1:
        if not regular(t0[0]): seq.append(None); continue
    more,i=bulk_image(t0,i)
    seq.append(t0[i:])
# bits
out=[]
for t,u in zip(seq,seq[1:]):
    if t is None or u is None: out.append((t,None)); continue
    U=M.G(t)
    bs=[y for y in (0,1) if split(U,y)==u]
    out.append((t,tuple(bs)))
pickle.dump(out,open(f'real_{mi}_{sys.argv[1]}.pkl','wb'))
c=collections.Counter(x[1] for x in out); print(c)
print(len(set(x[0] for x in out)))
