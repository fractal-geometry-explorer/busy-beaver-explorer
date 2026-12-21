import sys, random
from exp1 import le
rnd=random.Random(1)
for L in [5,10,20,40,80,160,320]:
    worst=0; outs={}
    for it in range(int(sys.argv[1])):
        j=rnd.randint(0,3)
        tl=[1]*j+[2]+[rnd.choice([1,2,0]) for _ in range(L)]+[rnd.choice([3,4,5,6,7])]
        res=le(tl)
        if res is None: print('FUEL',tl); continue
        k=res[0]+(str(res[3]) if res[0]!='halt' else '')
        outs[k]=outs.get(k,0)+1
        if res[0]!='halt' and (res[0]!='exL' or res[3]!=2): print('ODD',res[0],res[3],tl)
        if res[1]>worst: worst=res[1]; wt=tl
    print(L,outs,worst,wt[:40])
