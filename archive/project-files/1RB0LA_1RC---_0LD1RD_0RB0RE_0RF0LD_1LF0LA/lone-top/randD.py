import sys,js,sim,random
stop,N,trials,seed,allow3=int(sys.argv[1]),int(float(sys.argv[2])),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5])
random.seed(seed)
m=0
while m<stop: m+=1; sim.macro()
assert js.s==2
p=js.parse_rect(); word,d0,tp,zi=p
n=len(word)+1
sn=sim.snapshot()
for t in range(trials):
    sim.restore(sn)
    # rebuild L: keep L[:zi+1] (incl zero-run before base), then base 1^3, digits random, then 0 1
    base=js.L[:zi+1]
    js.L[:]=[list(x) for x in base]
    js.push(js.L,1,3)
    digs=[random.choice([-1,0,1,2]+([3] if allow3 else [])) for _ in range(n)]
    for d in digs:
        a,b=js.RL[d]; js.push(js.L,0,1); js.push(js.L,1,b); js.push(js.L,0,1); js.push(js.L,1,a)
    js.push(js.L,0,1); js.push(js.L,1,1)
    out='ok'; restarts=0; lastn=None
    for k in range(N):
        if sim.crit(): out=f'CRIT@{k}'; break
        r=sim.macro()
        if r not in('step','jump'): out=r; break
        if r=='jump':
            pp=js.parse_rect()
            if pp:
                nn=len(pp[0])+1
                if lastn==2 and nn==3: restarts+=1
                lastn=nn
    print(t,out,'restarts',restarts,''.join('m0123'[d+1] for d in digs),flush=True)
