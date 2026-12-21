import sys,js,sim,random
stop,lo,hi,N,trials,seed=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(float(sys.argv[4])),int(sys.argv[5]),int(sys.argv[6])
glo=int(sys.argv[7]) if len(sys.argv)>7 else None
random.seed(seed)
m=0
while m<stop: m+=1; sim.macro()
sn=sim.snapshot()
for t in range(trials):
    sim.restore(sn)
    ch=[]
    for i,(a,b) in enumerate(js.L):
        if a==1 and b>=lo: js.L[i][1]=random.randint(lo,hi); ch.append(js.L[i][1])
    if glo:
        for i,(a,b) in enumerate(js.R):
            if a==0 and b>=7 and i>0: js.R[i][1]=random.randint(glo,hi)
    out='ok'; restarts=0; lastn=None
    for k in range(N):
        if sim.crit(): out=f'CRIT@{k}'; break
        r=sim.macro()
        if r not in('step','jump'): out=r; break
        if r=='jump':
            n=len(js.parse_rect()[0])+1
            if lastn==2 and n==3: restarts+=1
            lastn=n
    print(t,out,'restarts',restarts,'L-ones',ch[:8],flush=True)
