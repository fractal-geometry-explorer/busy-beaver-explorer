import sys,pickle,collections; sys.path.insert(0,'/tmp/w/ai3')
from ai3 import *
from ai import Obj, canon
objs=pickle.load(open(sys.argv[1],'rb'))
post=collections.Counter(); brk=collections.Counter(); ex={}
for k,(g,start,p,desc) in objs.items():
    P=PROT[PN[p]]
    # walk pre states: states reachable through protocol answers from start with phase tracking
    seen=set(); todo=[(start,0)]
    while todo:
        s,ph=todo.pop()
        if (s,ph) in seen: continue
        seen.add((s,ph))
        for c,outs in g[s].items():
            for a,ns in outs:
                nx=[np_ for aa,np_ in P[ph].get(c,[]) if aa==a]
                if nx and ns is not None: todo.append((ns,nx[0])); continue
                # break edge
                if ns is None: key=(PN[p],ph,c,a,'-')
                else:
                    sub=Obj(g,ns); kk,C=canon(sub); key=(PN[p],ph,c,a,kk)
                brk[key]+=1; ex.setdefault(key,desc)
                post[key[4]]+=1
print('objects',len(objs),'break edges (distinct)',len(brk),'distinct post objects',len(post))
by=collections.Counter((k[0],k[1],k[2],k[3]) for k in brk)
for k,v in sorted(by.items()): print(k,v)
print()
posts={}
for k,v in brk.items(): posts.setdefault(k[4],[]).append((k[:4],v))
for i,(kk,lst) in enumerate(sorted(posts.items(),key=lambda x:str(x[0]))):
    if kk=='-': continue
    g=dict(kk)
    print('POST',i,'states',len(g),'used by',[l[0] for l in lst][:4])
    for s in sorted(g):
        print('    ',s,{c:sorted(o,key=str) for c,o in g[s]})
