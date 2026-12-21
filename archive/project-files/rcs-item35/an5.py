import sys; sys.path.insert(0,'/home/user/bbe/tools/py/rcs')
import rcs
from collections import Counter
sp=rcs.Spec('1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE',['1','0','01','10'],4,6,3,3,8,'',8)
s=rcs.Search(sp); s.add((('$',),0,('$',)))
gl,gr,_=rcs.seed_from_run(s,1e5); s.grams['L']|=gl; s.grams['R']|=gr
n0=len(s.seen)
s.run(maxproc=int(sys.argv[1]),log=lambda x:None)
new=list(s.seen)[:]
items=Counter(); Ls=Counter(); Rs=Counter(); qs=Counter()
for (L,q,R) in s.seen:
    qs[q]+=1; Ls[L]+=1; Rs[R]+=1
    for it in L+R: items[it]+=1
print('seen',len(s.seen),'distinct L',len(Ls),'distinct R',len(Rs),'items',len(items))
lit=Counter(len(it[1]) for it in items if it!='$' and it[0]=='s'); print('lit lens',sorted(lit.items()))
print('states',qs)
runs=[it for it in items if it!='$' and it[0]!='s']; print('runs',len(runs),sorted(runs,key=repr)[:60])
import random
for c in random.sample(sorted(s.seen,key=repr),15): print(rcs.show_cfg(*c))
