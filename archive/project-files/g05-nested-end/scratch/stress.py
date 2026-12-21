import subprocess,random,sys,re
from tok import tk
from collections import Counter
random.seed(int(sys.argv[1])); iters=int(sys.argv[2])
pool=[(12,"1,1,1,1,1,1,1,1","0001")]
Shapes=Counter(); halts=0
def ab(s):
    s=re.sub(r"a(\d+)",lambda m:"a%s"%(m.group(1) if int(m.group(1))<=4 else "[%d]"%(int(m.group(1))%3)),s)
    s=re.sub(r"( z2 (a2|a\[2\]))+"," W*",s)
    return s
for it in range(iters):
    r,ds,T=random.choice(pool)
    mode=random.random()
    if mode<0.6:
        j=random.randint(0,3); m=random.randint(1,7)
        dl=[random.choice([1,1,3,5])]+[random.choice([1,1,1,3,5,7]) for _ in range(m-1)]
        r=6*j+6; ds=",".join(map(str,dl))
    elif mode<0.8:
        r=random.choice([3,3,9,6,12]); ds=",".join(str(random.randint(0,4)) for _ in range(random.randint(1,6)))
    out=subprocess.run(["./nest",str(r),ds,T,str(random.choice([3000,20000,100000])),"1"],capture_output=True,text=True).stdout.split("\n")
    for line in out:
        if line.startswith("HALT"): halts+=1; print("HALT from",r,ds,T); break
        if line.startswith("OOB"): break
        if not line.startswith("E"): continue
        _,n,rr,dd,TT=line.split()
        Shapes[ab(tk(TT))]+=1
        if len(TT)<400 and random.random()<0.05: pool.append((int(rr),dd if dd!="-" else "0",TT))
    if len(pool)>3000: pool=random.sample(pool,1500)
print("halts",halts,"pool",len(pool))
for k,c in Shapes.most_common(): print(c,k)
