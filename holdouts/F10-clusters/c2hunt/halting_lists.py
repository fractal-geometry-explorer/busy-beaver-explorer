from lists import *
import random, itertools, collections
random.seed(1)
res=collections.Counter(); halts=[]
seps=[0,2,3]
def mk(blocks,ss,tail):
    g=[]
    for i,b in enumerate(blocks):
        g+=[1]*b
        if i<len(ss): g.append(ss[i])
    if tail is not None: g.append(tail)
    return tuple(g)
for nb in (1,2,3):
  for blocks in itertools.product(range(0,7),repeat=nb):
    for ss in itertools.product(seps,repeat=nb-1):
      for tail in (None,0,2,3):
        for z in (2,3):
          g=mk(blocks,ss,tail)
          if not g: continue
          r=step(z,g,maxm=20000)
          k=r if isinstance(r,str) else 'ok'
          res[k]+=1
          if k=='HALT': halts.append((z,rl(g)))
print(res)
import re
C=collections.Counter(str(z)+':'+re.sub(r'\d+','n',s).replace(' ','') for z,s in halts)
print(C.most_common(40))
print(halts[:60])
