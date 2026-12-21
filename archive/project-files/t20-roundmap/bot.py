import sys, random
sys.path.insert(0,'.')
from qweight import *
from collections import Counter
random.seed(int(sys.argv[1])); stat=Counter(); ex=[]
for it in range(int(sys.argv[2])):
    k=random.randint(1,30)
    u=nxt('V'*random.randint(1,6)+''.join(c if c=='V' else random.choice('KQ') for c in random_dyck(k)))
    if u is None: continue
    for r in range(12):
        p=pad(u)
        xs,mode,ns,new=formulas(p); m=mids(p,xs)
        L=len(p); j=L
        while j>0 and p[j-1]=='Q': j-=1
        blen=L-j
        c=0
        for i in range(j):
            if m[i]!='V' and mode[i+1]=='B': c+=1
        carry = blen>0 and all(m[i]=='K' for i in range(j,L))
        wq,wk,pk=weights(new) if new else (0,0,0)
        key=(c==0, carry, blen>=3)
        stat[key]+=1
        if c==0 and carry and blen>=3 and len(ex)<5: ex.append((u,float(wk+pk)))
        if new is None: stat['dead']+=1; break
        u=new
        if len(u)>3000: break
for k,v in sorted(stat.items(),key=str): print(k,v)
for e in ex: print(e)
