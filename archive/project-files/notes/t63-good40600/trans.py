import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/py')
from rsim import Sim
N=float(sys.argv[1])
s=Sim(); s.st=3; trip=0; prev=None
while s.steps<N:
    if s.at_left():
        trip+=1
        r=s.runs()
        if prev is not None and len(prev)>2 and prev[2]<=3 and trip>20:
            print(trip-1, prev[:10]); print(trip, r[:10]); print()
        prev=r
    s.step()
