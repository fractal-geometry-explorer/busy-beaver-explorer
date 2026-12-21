from srtrace import *
import itertools, collections, sys
depth=int(sys.argv[1]); maxn=int(sys.argv[2]); vals=int(sys.argv[3])
res=collections.defaultdict(collections.Counter)
for n in range(0,maxn+1):
    for Y in itertools.product(range(0,vals),repeat=n):
        (s,st,kids),tape=sr(1,list(Y))
        res[Y[:depth]][s]+=1
for k in sorted(res): print(k, dict(res[k]))
