import os
import sys
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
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
