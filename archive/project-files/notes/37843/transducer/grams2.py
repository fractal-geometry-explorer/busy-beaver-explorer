import sys, collections, pickle
sys.argv=['x']
from tr3 import toks_of, ab
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py')
from relax import relaxed
N=6
G=collections.Counter()
def watch(t):
    s=['^']+[ab(x) if type(x) is int else x for x in toks_of(t)]+['$']
    if len(s)<N: G[tuple(s)]+=1
    for i in range(len(s)-N+1): G[tuple(s[i:i+N])]+=1
for seed in range(1,13): relaxed(seed,8000,0,watch=watch)
pickle.dump(G,open('real6.pkl','wb'))
print(len(G))
for pat in [('E','w0',1,'w110','E','w0'),('O','w0',1,'w1110','E','w0'),('w0',1,'w110','E','w0',1)]:
    print(pat, G.get(pat,0))
print([g for g in G if 'w110' in g and g[g.index('w110')-2:g.index('w110')]!=('w10',1)][:20])
