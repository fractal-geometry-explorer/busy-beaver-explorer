import pickle, sys
from collections import deque
nodes,edges=pickle.load(open(sys.argv[1],'rb'))
want=sys.argv[2]; sub=sys.argv[3] if len(sys.argv)>3 else ''
adj={}
for a,k,i,b in edges: adj.setdefault(a,[]).append((k,i,b))
prev={0:None}; dq=deque([0]); target=None
while dq:
    v=dq.popleft()
    for k,i,b in adj.get(v,[]):
        if b is None:
            if k.startswith(want) and sub in str(i) and target is None: target=(v,k,i)
            continue
        if b not in prev: prev[b]=(v,k); dq.append(b)
v,k,i=target
while prev[v] is not None:
    print(nodes[v]); u,kk=prev[v]; print('   ^',kk); v=u
print(nodes[v]); print('LEAF',k,i)
