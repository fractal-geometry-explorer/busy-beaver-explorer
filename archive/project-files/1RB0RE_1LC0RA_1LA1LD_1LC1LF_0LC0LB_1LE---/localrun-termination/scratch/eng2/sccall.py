import sr
import pickle, sys, re
from collections import Counter, defaultdict
sys.setrecursionlimit(1000000)
summ,ex=pickle.load(open(sys.argv[1],'rb'))
def sccs_of(n, edges):
    g=defaultdict(list)
    for a,k,i,b in edges:
        if b is not None: g[a].append((b,k))
    idx={};low={};st=[];on=set();out=[];c=[0]
    def dfs(v):
        stack=[(v,iter(g[v]))]; idx[v]=low[v]=c[0]; c[0]+=1; st.append(v); on.add(v)
        while stack:
            u,it=stack[-1]
            adv=False
            for w,k in it:
                if w not in idx:
                    idx[w]=low[w]=c[0]; c[0]+=1; st.append(w); on.add(w); stack.append((w,iter(g[w]))); adv=True; break
                elif w in on: low[u]=min(low[u],idx[w])
            if adv: continue
            stack.pop()
            if stack: low[stack[-1][0]]=min(low[stack[-1][0]],low[u])
            if low[u]==idx[u]:
                comp=[]
                while True:
                    w=st.pop(); on.discard(w); comp.append(w)
                    if w==u: break
                out.append(comp)
    for v in range(n):
        if v not in idx: dfs(v)
    return out,g
kinds=Counter()
for key,(nodes,edges) in ex.items():
    comps,g=sccs_of(len(nodes),edges)
    for comp in comps:
        s=set(comp)
        inner=[k.split('+')[0] for a in comp for b,k in g[a] if b in s]
        if not inner: continue
        sig=tuple(sorted(set(re.sub(r'\.last','',x) for x in inner)))
        kinds[sig]+=1
for k,v in kinds.most_common(): print(v,k)
want=sys.argv[2:] 
for key,(nodes,edges) in ex.items():
    comps,g=sccs_of(len(nodes),edges)
    for comp in comps:
        s=set(comp)
        inner=[(a,k,b) for a in comp for b,k in g[a] if b in s]
        if not inner: continue
        sig=set(re.sub(r'\.last','',k.split('+')[0]) for a,k,b in inner)
        if any(w in sig for w in want):
            print('== key',key,'size',len(comp))
            for a,k,b in inner[:12]: print('   ',nodes[a][:110],' --',k,'-> ',nodes[b][:110])
