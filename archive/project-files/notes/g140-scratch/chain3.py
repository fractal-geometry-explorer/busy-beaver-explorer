import sys,collections,time
sys.path.insert(0,'/tmp/g140')
from fastsim3 import *
runs=parse('1 4 3');first={};c=collections.Counter();t0=time.time()
N=int(sys.argv[1])
for i in range(2,N):
    runs,n=simple(runs)
    try: r,ph,ev=reset_runs(runs[1:-1])
    except Odd as e: print('ODD at reset',i,e); break
    for e in ev: k=e[0]; c[k]+=1; first.setdefault(k,i)
    if i in (10,20,21,22): print(i, show(r)[:300])
    runs=r
    if time.time()-t0>float(sys.argv[2]): break
print('reached reset',i,'runs',len(runs),'largest digit has',max(len(str(d)) for d,k in runs),'decimal digits')
for k in first: print(' ',k,'first at',first[k],'count',c[k])
