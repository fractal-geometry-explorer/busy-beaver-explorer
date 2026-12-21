import sys, random, time
import fastx
from collections import Counter
seed=int(sys.argv[1]); N=int(sys.argv[2]); E=int(sys.argv[3]); TL=float(sys.argv[4]); R=int(sys.argv[5])
random.seed(seed)
halts=0; stuck=0; tr=Counter(); nev=0; hev=Counter(); done=0; t0=time.time()
for i in range(N):
    if time.time()-t0>TL: break
    n=random.randint(1,4); ds=[random.randint(1,R) for _ in range(n)]
    try:
        for e,(cyc,a,new) in enumerate(fastx.events(ds,E)):
            nev+=1; t=(a^(a+1)).bit_length()-1; tr[min(t,10)]+=1
            if new is None: halts+=1; hev[(e,a)]+=1; break
    except fastx.Stuck: stuck+=1
    done+=1
    if fastx.exit_.cache_info().currsize>1_000_000: fastx.exit_.cache_clear()
print("seed",seed,"starts",done,"halts",halts,"stuck",stuck,"events",nev)
print("halt (event#,value):count",sorted(hev.items()))
print("trailing ones",sorted(tr.items()),flush=True)
