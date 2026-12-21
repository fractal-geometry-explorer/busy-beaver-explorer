import sr,pickle,sys
from collections import deque
summ,ex=pickle.load(open(sys.argv[1],'rb'))
nodes,edges=ex['ROOT']
want=sys.argv[2]; n=int(sys.argv[3]) if len(sys.argv)>3 else 2
bad=[a for a,k,i,b in edges if k.startswith(want)]
pred={}
for a,k,i,b in edges:
    if b is not None: pred.setdefault(b,[]).append((a,k))
seen=set()
for tgt in bad:
  if len(seen)>=n: break
  q=deque([tgt]); par={tgt:None}
  while q:
    x=q.popleft()
    if x==0: break
    for a,k in pred.get(x,[]):
        if a not in par: par[a]=(x,k); q.append(a)
  path=[]; x=0
  while True:
    path.append(nodes[x][:150]); p=par[x]
    if p is None: break
    path.append('   -- '+p[1]); x=p[0]
  s='\n'.join(path)
  if s in seen: continue
  seen.add(s); print(s); print('====')
