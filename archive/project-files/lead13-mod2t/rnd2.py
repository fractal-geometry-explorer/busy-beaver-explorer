import sys, random, time
import fastx
from collections import Counter
seed=int(sys.argv[1]); mode=sys.argv[2]; E=int(sys.argv[3]); TL=float(sys.argv[4])
random.seed(seed)
# real orbit configs right after each of the first 12 left-end visits
base=[]; ds=[26,13,9,6]
for e,(cyc,a,new) in enumerate(fastx.events(ds,12)): base.append(new)
halts=0; stuck=Counter(); tr=Counter(); nev=0; pred=0.0; done=0; t0=time.time(); hl=[]
while time.time()-t0<TL:
    if mode=='R':
        n=random.randint(1,5); ds=[random.randint(1,200) for _ in range(n)]
    else:
        ds=list(random.choice(base[3:10])); i=random.randrange(len(ds)); ds[i]=max(1,ds[i]+random.choice([-1,1])*random.randint(1,5))
    try:
        for e,(cyc,a,new) in enumerate(fastx.events(ds,E)):
            nev+=1; t=(a^(a+1)).bit_length()-1; tr[min(t,10)]+=1; pred+=2.0**-(a.bit_length()-1)
            if new is None: halts+=1; hl.append((e,a)); break
    except fastx.Stuck as s: stuck[s.args[0]]+=1
    done+=1
    if fastx.exit_.cache_info().currsize>1_000_000: fastx.exit_.cache_clear()
print("mode",mode,"seed",seed,"starts",done,"halts",halts,"predicted by 2^-(b-1)",round(pred,1),"events",nev)
print(" stuck by level",sorted(stuck.items()))
print(" halts (event#,value)",sorted(Counter(hl).items())[:30])
print(" trailing ones",sorted(tr.items()),flush=True)
