import pickle,collections
from chain import nxt
succ,dist,vis,idx=pickle.load(open('chain_28.pkl','rb'))
# BFS with parent pointers
par={():None};q=collections.deque([()]);goal=None
while q:
    T=q.popleft()
    for r,n in enumerate(succ[T]):
        if n=='H': goal=(T,r);break
        if n in succ and n not in par: par[n]=(T,r);q.append(n)
    if goal: break
T,r=goal;path=[(T,r)]
while par[T]: T,r0=par[T]; path.append((T,r0))
path.reverse()
print(len(path))
for T,r in path: print(r, list(T))
