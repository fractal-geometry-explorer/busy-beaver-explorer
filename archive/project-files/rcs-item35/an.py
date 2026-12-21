import sys, random; sys.path.insert(0,'/home/user/bbe/tools/py/rcs')
import rcs
from collections import Counter
kv=dict(a.split('=',1) for a in sys.argv[2:])
sp=rcs.Spec(sys.argv[1],kv['words'].split(','),int(kv['P']),int(kv['T']),int(kv['RUNMIN']),int(kv['N']),int(kv['RAD']),kv.get('CHECK',''),int(kv['LITMAX']))
s=rcs.Search(sp); s.add((('$',),0,('$',)))
gl,gr,_=rcs.seed_from_run(s,float(kv['SEED'])); s.grams['L']|=gl; s.grams['R']|=gr
n0=len(s.seen)
s.run(maxproc=int(float(kv['MAXPROC'])),log=lambda x:None)
items=Counter(); Ls=Counter(); Rs=Counter(); qs=Counter()
for (L,q,R) in s.seen:
    qs[q]+=1; Ls[L]+=1; Rs[R]+=1
    for it in L+R: items[it]+=1
print('seen',len(s.seen),'seeded',n0,'distinct L',len(Ls),'distinct R',len(Rs),'items',len(items), 'fails',s.fails[:1])
print('L lens',Counter(len(L) for L in Ls)); print('R lens',Counter(len(R) for R in Rs))
lit=Counter(len(it[1]) for it in items if it!='$' and it[0]=='s'); print('lit lens',sorted(lit.items()))
new=[c for c in s.queue[n0:]]
for c in random.Random(1).sample(new,min(25,len(new))): print(rcs.show_cfg(*c))
