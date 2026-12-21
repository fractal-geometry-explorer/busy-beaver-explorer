import random,sys
cells=lambda t:"0".join("1"*int(r) for r in t.split("."))
S,first,lead,n,seed,p,sep=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]),float(sys.argv[6]),sys.argv[7]
rng=random.Random(seed)
for _ in range(n):
    r="".join("1" if rng.random()<p else "0" for _ in range(400))
    print(S,"0"*lead+cells(first)+sep+r+"0"*64)
