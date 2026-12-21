import random,sys,collections
sys.path.insert(0,'/tmp/g140')
from dtest import run
import fastsim3 as fastsim
from fastsim3 import reset_runs, Odd
def runs_of(ds):
    r=[]
    for d in ds:
        if r and r[-1][0]==d: r[-1][1]+=1
        else: r.append([d,1])
    return r
def model(ds):
    r,ph,ev=reset_runs(runs_of(ds[1:-1]))
    out=[]
    for d,k in r: out+=[d]*k
    return out,ev
random.seed(int(sys.argv[1])); n=int(sys.argv[2]); maxd=int(sys.argv[3]); maxl=int(sys.argv[4])
bad=0;cnt=collections.Counter();stats=collections.Counter()
for t in range(n):
    ds=[1]+[random.randint(2,maxd) for _ in range(random.randint(1,maxl))]+[1]
    try: m,ev=model(ds)
    except Odd as e: m,ev=('ODD',str(e)),[]
    except Exception as e: m,ev=('ERR',repr(e)),[]
    d=run(ds,2*10**9)
    kinds=set(e[0] for e in ev)
    for k in kinds: cnt[k]+=1
    if isinstance(d,list) or d[1]!=m:
        bad+=1; stats['bad']+=1
        if bad<=400: print('MISMATCH',ds,'model',m,'direct',d,kinds)
    else: stats['ok']+=1
print(stats,dict(cnt))
