import os,sys
P='/home/user/busy-beaver-explorer/holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/py'
sys.path.insert(0,P)
from rsim import Sim
import runs as R
from monitor import canon
steps,moves=float(sys.argv[1]),int(sys.argv[2])
s,trips=Sim(),[]
s.st=3
while s.steps<steps:
    s.step()
    if s.at_left(): trips.append(canon(s.runs()))
for T in [int(x) for x in sys.argv[3:]]:
    seen,nb,nh,best=set(),0,0,None
    for r in trips:
        q=tuple(x if x<T else T+(x-T)%4 for x in r)
        if q in seen: continue
        seen.add(q)
        sim=R.start(list(q)); bad=False; halted=False
        for _ in range(moves):
            if sim.st<=1 and sim.h==1 and all(rr[0]==0 and rr[1]==1 for rr in sim.L): bad=True; break
            if not sim.step(): halted=True; break
        nb+=bad; nh+=halted
        if bad and (best is None or sum(q)<sum(best[0])): best=(q,r)
    print(f"T={T}: {len(seen)} lists, {nb} bad, {nh} halt", best, flush=True)
