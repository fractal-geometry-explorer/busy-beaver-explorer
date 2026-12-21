import os,sys,random
P='/home/user/busy-beaver-explorer/holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/py'
sys.path.insert(0,P)
from rsim import Sim
import runs as R
from monitor import canon
T=int(sys.argv[1]); spread=int(sys.argv[2]); walks=int(sys.argv[3]); length=int(sys.argv[4]); seed=int(sys.argv[5])
random.seed(seed)
s,trips=Sim(),[]
s.st=3
while s.steps<2e7:
    s.step()
    if s.at_left(): trips.append(canon(s.runs()))
def mini(r): return [x if x<T else T+(x-T)%4+4*random.randrange(spread) for x in r]
nb=nh=0
for w in range(walks):
    r=mini(random.choice(trips)); hist=[r]
    for k in range(length):
        sim=R.start(list(r)); res=None
        for _ in range(2000000):
            if sim.st<=1 and sim.h==1 and all(rr[0]==0 and rr[1]==1 for rr in sim.L): res='bad'; break
            if not sim.step(): res='halt'; break
            if sim.at_left() and sim.steps>0: res='trip'; break
        if res=='bad':
            nb+=1; print('BAD walk',w,'trip',k,'from',hist[-3:],flush=True); break
        if res=='halt': nh+=1; break
        if res is None: break
        r=mini(canon(sim.runs())); hist.append(r)
print(f'T={T} spread={spread} walks={walks} len={length}: bad {nb} halt {nh}',flush=True)
