import pickle,collections
from g import *
seen=pickle.load(open('bfs300000.pkl','rb'))
ctx=collections.Counter(); life=collections.Counter()
# lifetime via BFS graph: for tails with 1_0, does each successor still have the same 1_0? approximate: count tails with 1_0 whose predecessor (any) had one
has=lambda t:(1,0) in t
for t in seen:
    if not has(t): continue
    i=t.index((1,0))
    ctx[fmt(t[max(0,i-4):])]+=1
for k,v in ctx.most_common(40): print(v,k)
print(len(ctx))
