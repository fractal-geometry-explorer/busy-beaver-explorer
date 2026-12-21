import os,sys,random
P='/home/user/busy-beaver-explorer/holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/py'
sys.path.insert(0,P)
from rsim import Sim
import runs as R
from monitor import canon
m=int(sys.argv[1]); tries=int(sys.argv[2]); moves=int(sys.argv[3]); mode=sys.argv[4]; random.seed(int(sys.argv[5]))
s,trips=Sim(),[]
s.st=3
while s.steps<3e8:
    s.step()
    if s.at_left(): trips.append(canon(s.runs()))
trips=trips[50:]
nb=nh=0
for t in range(tries):
    a=random.choice(trips); b=random.choice(trips)
    if mode=='splice': q=a[:m]+b[m:]
    elif mode=='shuffle': rest=a[m:]; random.shuffle(rest); q=a[:m]+rest
    elif mode=='random': q=a[:m]+[random.choice([1,2,3,4,5,6,7,8,9,10,11,12,20,33,50]) for _ in range(len(a)-m)]
    sim=R.start(list(q)); bad=False; halted=False
    for _ in range(moves):
        if sim.st<=1 and sim.h==1 and all(rr[0]==0 and rr[1]==1 for rr in sim.L): bad=True; break
        if not sim.step(): halted=True; break
    nb+=bad; nh+=halted
    if bad and nb<=5: print('BAD',q[:12],flush=True)
print(f'm={m} mode={mode}: {tries} tries, bad {nb}, halt {nh}',flush=True)
