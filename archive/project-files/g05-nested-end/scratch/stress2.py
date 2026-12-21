import subprocess,random,sys
random.seed(int(sys.argv[1])); iters=int(sys.argv[2])
pool=[(12,"1,1,1,1,1,1,1,1","0001")]
halts=0; ev=0
for it in range(iters):
    r,ds,T=random.choice(pool)
    if random.random()<0.7:
        j=random.randint(0,3); m=random.randint(1,5)
        dl=[1]+[random.choice([1,1,3,5,7]) for _ in range(m-1)]
        r=6*j+6; ds=",".join(map(str,dl))
    out=subprocess.run(["./nest",str(r),ds,T,str(random.choice([300,1000,3000])),"1"],capture_output=True,text=True).stdout.split("\n")
    for line in out:
        if line.startswith("HALT"): halts+=1; print("HALT from",r,ds,T); break
        if not line.startswith("E"): continue
        _,n,rr,dd,TT=line.split(); ev+=1
        if int(rr)%3==0 and len(TT)<250 and random.random()<0.3: pool.append((int(rr),dd if dd!="-" else "1",TT))
    if len(pool)>4000: pool=random.sample(pool,2000)
print("halts",halts,"events",ev,"pool",len(pool))
