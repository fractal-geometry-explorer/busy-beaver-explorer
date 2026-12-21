import sys, random; sys.path.insert(0,'/home/user/bbe/tools/py/rcs')
import rcs, soundness
rng=random.Random(5); n=0; closed=0; out=[]
while n<int(sys.argv[1]):
    m=soundness.rand_machine(5,rng)
    if soundness.halts_at(m,20000) is not None: continue
    n+=1; ok=False
    for st in [dict(words=['1','0'],P=2,T=4,RUNMIN=2,N=3,RAD=4,LITMAX=1), dict(words=['1','0','10','110'],P=3,T=4,RUNMIN=2,N=3,RAD=4,LITMAX=3)]:
        s=rcs.Search(rcs.Spec(m,**st)); s.add((('$',),0,('$',)))
        if s.run(maxproc=20000,log=lambda x:None): ok=True; break
    closed+=ok
print('random 5-state machines without a halt in 20000 steps: %d, closed by rcs: %d'%(n,closed))
