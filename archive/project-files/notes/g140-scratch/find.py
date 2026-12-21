import sys,random
sys.path.insert(0,'/tmp/g140');sys.path.insert(0,'/tmp/g140/d')
import fastsim3 as F
from dtest import run
random.seed(int(sys.argv[1]));want=sys.argv[2];n=0;tries=0
src=open('/tmp/g140/fastsim3.py').read().replace("else: raise Odd(('marker under P-on-P',stack))","else: raise Odd(('marker under P-on-P',stack,p,r,r2,[list(o) for o in out],R))")
ns={};exec(compile(src,'f','exec'),ns)
while n<int(sys.argv[3]) and tries<200000:
    tries+=1
    ds=[1]+[random.randint(2,int(sys.argv[4])) for _ in range(random.randint(1,int(sys.argv[5])))]+[1]
    try: ns['reset_runs']([[d,1] for d in ds[1:-1]]); continue
    except ns['Odd'] as e:
        if want not in str(e): continue
        n+=1; print(ds,'direct',run(ds,10**10)); print('   ',e)
    except Exception as e: continue
print('tries',tries)
