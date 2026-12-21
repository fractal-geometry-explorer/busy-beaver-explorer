import sys, json
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py/bbtools')
import cjump
cjump.GAPMAX=40; cjump.SEPMAX=40
_learn=cjump.learn
def learn2(sim,key,nev=64,log=None):
    cjump.ALLOW_GAP=False
    m=_learn(sim,key,nev,log)
    if m is not None and cjump.room(m,sim)[0]>=1<<12: return m
    cjump.ALLOW_GAP=True
    m2=_learn(sim,key,nev,log)
    return m2 if m2 is not None else m
cjump.learn=learn2
out=open(sys.argv[3],'a')
_lb=cjump.learn_best
def lb(sim,keys,nev):
    m=_lb(sim,keys,nev)
    if m is not None:
        t=bytes(sim.seg(sim.lo,sim.hi+1))
        out.write(json.dumps(dict(steps=sim.steps,lo=sim.lo,head=sim.head,state=sim.state,tape=''.join(map(str,t)),model=m.desc(),counters=m.counters(sim)))+'\n'); out.flush()
    return m
cjump.learn_best=lb
tm=sys.argv[1]; tl=float(sys.argv[2])
s,info=cjump.accel(tm,10**3000,tl,verbose=1)
print(s.steps,info)
