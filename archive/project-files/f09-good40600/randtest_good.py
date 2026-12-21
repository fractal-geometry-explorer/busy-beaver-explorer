import os,sys,random
P='/home/user/busy-beaver-explorer/holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/py'
sys.path.insert(0,P)
from rsim import Sim
import runs as R
from monitor import canon
steps,moves,T,spread,tries=float(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5])
random.seed(int(sys.argv[6]) if len(sys.argv)>6 else 1)
s,trips=Sim(),[]
s.st=3
while s.steps<steps:
    s.step()
    if s.at_left(): trips.append(canon(s.runs()))
nb=nh=0; found=[]
for t in range(tries):
    r=random.choice(trips)
    q=[x if x<T else T+(x-T)%4+4*random.randrange(spread) for x in r]
    sim=R.start(list(q)); bad=False; halted=False
    for _ in range(moves):
        if sim.st<=1 and sim.h==1 and all(rr[0]==0 and rr[1]==1 for rr in sim.L): bad=True; break
        if not sim.step(): halted=True; break
    nb+=bad; nh+=halted
    if bad: found.append((sum(q),q,r)); print('BAD',q,'from',r,'steps',sim.steps,flush=True)
print(f"T={T} spread={spread}: {tries} tries, {nb} bad, {nh} halt",flush=True)
