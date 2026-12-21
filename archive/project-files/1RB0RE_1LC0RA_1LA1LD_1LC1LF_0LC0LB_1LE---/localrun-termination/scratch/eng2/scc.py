import sr, sys, os, pickle
from collections import Counter, defaultdict
summ=[]
for it in range(10):
    E=sr.Explorer(summ, maxnodes=6000, maxmoves=3000)
    ok=E.explore(sr.starts())
    new=sr.exits_to_summ(E.exstruct)
    if sorted(map(str,new))==sorted(map(str,summ)): break
    summ=new
print('summaries',len(summ),'nodes',len(E.nodes))
pickle.dump((summ,[str(n) for n in E.nodes],E.edges),open('srgraph.pkl','wb'))
# SCCs
g=defaultdict(list)
for a,k,i,b in E.edges:
    if b is not None: g[a].append((b,k))
idx={};low={};st=[];on=set();sccs=[];c=[0]
sys.setrecursionlimit(100000)
def dfs(v):
    idx[v]=low[v]=c[0];c[0]+=1;st.append(v);on.add(v)
    for w,k in g[v]:
        if w not in idx: dfs(w);low[v]=min(low[v],low[w])
        elif w in on: low[v]=min(low[v],idx[w])
    if low[v]==idx[v]:
        comp=[]
        while True:
            w=st.pop();on.discard(w);comp.append(w)
            if w==v:break
        sccs.append(comp)
for v in range(len(E.nodes)):
    if v not in idx: dfs(v)
for comp in sccs:
    s=set(comp)
    inner=[(a,k,b) for a in comp for b,k in g[a] if b in s]
    if not inner: continue
    print('SCC size',len(comp),Counter(k for a,k,b in inner))
    for v in comp[:6]: print('    ',E.nodes[v])
# cycles without Ptok edges?
for comp in sccs:
    s=set(comp)
    h=defaultdict(list)
    for a in comp:
        for b,k in g[a]:
            if b in s and not k.startswith('Ptok'): h[a].append(b)
    # detect cycle
    color={}
    def cyc(v):
        color[v]=1
        for w in h[v]:
            if color.get(w)==1: return True
            if w not in color and cyc(w): return True
        color[v]=2; return False
    if any(cyc(v) for v in comp if v not in color): print('CYCLE WITHOUT Ptok in SCC of size',len(comp))
print('cycle check done')
from karp import weight, max_mean_cycle
for comp in sccs:
    s=set(comp)
    if len(comp)<2: continue
    ids={v:i for i,v in enumerate(comp)}
    ed=[(ids[a],ids[b],weight(k)) for a in comp for b,k in g[a] if b in s]
    print('SCC',len(comp),'max mean cycle weight',max_mean_cycle(len(comp),ed), Counter(k for a in comp for b,k in g[a] if b in s and 'fold' in k))
