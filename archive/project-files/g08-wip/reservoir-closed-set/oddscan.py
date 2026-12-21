import gen,sys
from fam import name
n0,n1,part=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
for n in range(n0|1,n1,2):
    if (n//2)%4!=part: continue
    r=gen.end(n); print(n, name(r[-1]) if r[0]=="EPOCH" else r[0], flush=True)
