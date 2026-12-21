# Run accel.py and dump, at each right-end arrival, the full tape (lo..hi) with head and state; and all events.
import sys, json
sys.path.insert(0, '.')
from accel import Acc, Halt
class D(Acc):
    def __init__(s,*a,**k):
        super().__init__(*a,**k); s.edges=[]
    def step(s):
        h0=s.h; r=super().step()
        if s.h>h0 and s.h>=s.hi and s.get(s.h)==0 and s.h>max(s.c,default=0):
            lo=min(s.c); s.edges.append(dict(t=s.t,q='ABCDEF'[s.q],h=s.h,lo=lo,tape=''.join(str(s.get(p)) for p in range(lo,s.h+1)), base=s.base))
        return r
a=D(log=lambda *x:None)
try: a.main(tmax=float(sys.argv[1]))
except Halt as h: print('HALT',h)
json.dump(dict(edges=a.edges,events=a.events),open(sys.argv[2],'w'))
print(len(a.edges),len(a.events),a.t)
