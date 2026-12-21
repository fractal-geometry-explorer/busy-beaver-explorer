from load import *
import collections
seen=pickle.load(open('seen1000000.pkl','rb'))
M=FastModel(MACHINES[0])
ones=[t for t in seen if (1,0) in t and len(t)-t.index((1,0))==2]
def life(t,cap=40,nodecap=200000):
    i=t.index((1,0)); suf=t[i-2:]
    best=0; bp=None; stack=[(t,0,(fmt(t),))]; n=0; maxd=0
    vis=set()
    while stack:
        u,dep,h=stack.pop(); n+=1
        if n>nodecap: return 'NODECAP',maxd,h
        U=M.G(u)
        if isinstance(U,str): return 'HALT',dep,h
        for y in (0,1):
            v=split(U,y)
            if v[-len(suf):]==suf and len(v)>len(suf):
                if dep+1>=cap: return 'DEEP',dep,h
                if v in vis: return 'CYCLE',dep,h
                vis.add(v)
                stack.append((v,dep+1,h+(fmt(v),)))
            else:
                if dep+1>best: best=dep+1; bp=h+('->'+fmt(v),)
    return best,n,bp
L=collections.Counter(); ex={}
for t in ones:
    r=life(t); L[r[0]]+=1
    if r[0] not in ex: ex[r[0]]=r
print(sorted(L.items(),key=str))
for k in ex:
    print(k, ex[k][1]); print('\n'.join(ex[k][2][-12:]))
