import sr, pickle, sys, os
from bbtools.symtm import Config
from collections import deque
summ,ex=pickle.load(open(sys.argv[1],'rb'))
key=sys.argv[2]; want=sys.argv[3]
E=sr.Explorer(summ,maxnodes=100000,maxmoves=3000)
E.explore([Config.parse(key)])
nodes=[str(n) for n in E.nodes]
bad=set(a for a,k,i,b in E.edges if k.startswith(want))
pred={}
for a,k,i,b in E.edges:
    if b is not None: pred.setdefault(b,[]).append((a,k))
q=deque(bad); par={x:None for x in bad}
while q:
    x=q.popleft()
    if x==0: break
    for a,k in pred.get(x,[]):
        if a not in par: par[a]=(x,k); q.append(a)
x=0
while True:
    print(nodes[x][:170]); p=par[x]
    if p is None: break
    print('   --',p[1]); x=p[0]
print('exit info:',[i for a,k,i,b in E.edges if a==x and k.startswith(want)][:1])
