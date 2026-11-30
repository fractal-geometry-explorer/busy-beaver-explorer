import random,sys
cells=lambda t:"0".join("1"*int(r) for r in t.split("."))
S,first,lead,n,seed,p,L=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]),float(sys.argv[6]),int(sys.argv[7])
rng=random.Random(seed)
tail="".join(cells(x)+"00" for x in ["1.1","1.1.7","1.1","1.1.7.7"]*60)
for _ in range(n):
    r=""
    while len(r)<L:
        x="1" if rng.random()<p else "0"
        if x=="0" and r.endswith("00"): continue
        r+=x
    print(S,"0"*lead+cells(first)+"00"+r+"00"+tail+"0"*64)
