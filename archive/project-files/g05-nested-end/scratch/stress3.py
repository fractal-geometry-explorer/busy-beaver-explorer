import subprocess,random,sys
from stok import stoks
random.seed(int(sys.argv[1])); iters=int(sys.argv[2])
pool=[(12,"1,1,1,1,1,1,1,1","0001")]
found=0
for it in range(iters):
    r,ds,T=random.choice(pool)
    if random.random()<0.7:
        j=random.randint(0,3); m=random.randint(1,5)
        dl=[1]+[random.choice([1,1,3,5,7]) for _ in range(m-1)]
        r=6*j+6; ds=",".join(map(str,dl))
    out=subprocess.run(["./nest",str(r),ds,T,str(random.choice([300,1000,3000])),"1"],capture_output=True,text=True).stdout.split("\n")
    prev=("start",r,ds,T)
    for line in out:
        if not line.startswith("E"): continue
        _,n,rr,dd,TT=line.split()
        if "0011" in TT and "0011" not in T:
            print("BAD at",n,rr,dd,stoks(TT[1:])[:100]); print("   prev",prev[0],prev[1],prev[2],stoks(prev[3][1:])[:100]); print("   start",r,ds,stoks(T[1:])[:100]); found+=1; break
        prev=(n,rr,dd,TT)
        if int(rr)%3==0 and len(TT)<250 and random.random()<0.3: pool.append((int(rr),dd if dd!="-" else "1",TT))
    if found>=4: break
