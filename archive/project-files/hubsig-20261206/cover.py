import json, collections, os, sys
os.environ.setdefault('OUT','out')
import match
from match import load, canon, periodic, K
ms=[l.split()[0] for l in open('ms.txt')]
pos={}  # m -> list of (index, hash)
idx=collections.defaultdict(set)
for m in ms:
    L=[]; base=0
    for seg in load('out/%s.txt'%m):
        for i in range(0,len(seg)-K+1):
            c=canon(seg[i:i+K])
            if len(set(c))<3 or periodic(c): continue
            L.append((base+i,hash(c)))
        base+=len(seg)
    pos[m]=(L,base); 
    for _,h in L: idx[h].add(m)
B=int(sys.argv[2]) if len(sys.argv)>2 else 500
v=json.load(open(sys.argv[1]))
for o in v:
    cov=[]
    for x,y in ((o['a'],o['b']),(o['b'],o['a'])):
        L,n=pos[x]; nb=max(1,(n+B-1)//B); hit=set(); tot=set()
        for i,h in L:
            tot.add(i//B)
            if y in idx[h] and len(idx[h])<=6: hit.add(i//B)
        cov.append(round(len(hit)/max(1,len(tot)),3))
    o['cov']=cov
json.dump(v,open(sys.argv[1].replace('.json','_cov.json'),'w'),indent=0)
v.sort(key=lambda o:-min(o['cov']))
for o in v[:30]: print(o['cov'],o['score'],round(o['al'],2),'d=%d'%o['dist'],o['fa'],o['fb'],o['a'],o['b'])
