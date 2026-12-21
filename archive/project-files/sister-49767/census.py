"""Census of transducer steps: for each reading state, the digit blocks a step consumes, its end state, dn, e and the
event structure (passes P, phases with widths)."""
import sys, random, collections, json
import famtrace as F
STATES=[('1','0110101'),('001','0110111'),('0001','0110101'),('0001','0110111'),('1001','0110101'),('1001','0110111'),('11','0110111')]
random.seed(1)
res=collections.defaultdict(dict)
for suf,H in STATES:
    for t in range(int(sys.argv[1])):
        L=random.randint(1,14)
        low=[random.random()<0.5 for _ in range(L)]
        # sometimes force a long run of ones at the bottom or after a short prefix
        if random.random()<0.5:
            r=random.randint(0,10); a=random.randint(0,3)
            low=[random.random()<0.5 for _ in range(a)]+[True]*r+[random.random()<0.5 for _ in range(4)]
        X=low+[random.random()<0.5 for _ in range(12)]+[True]
        V=random.getrandbits(200)|(1<<200); nv=204
        r=F.step(X,suf,H,V,nv)
        if not isinstance(r[0],tuple): res[(suf,H)][('?',str(r[0]))]=1; continue
        cl,ev,_=r; q=len(X)-len(cl[0])
        dig="".join('1' if b else '0' for b in reversed(X[:q]))
        D=(1<<nv)-V; D2=(1<<cl[4])-cl[3]; dn=cl[4]-nv; e=D2-(D<<dn)
        evs=" ".join(f"w{x[1]}u{x[2]}t{x[3]}" for x in ev if x[0]=='phase' and x[3]>0)
        res[(suf,H)][dig]=(cl[1],cl[2][-2:],dn,e,evs)
for k,v in res.items():
    print(k)
    for dig in sorted(v,key=lambda d:(len(d),d)):
        print("   %-14s -> %s"%(dig, v[dig]))
