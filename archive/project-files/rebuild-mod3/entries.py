# Record every entry of the head into the last block of 1s (moving right from a 0 onto a 1 with only 1s up to the
# right end of the tape): step, state, block length, and the 60 cells before the block.  Also right-end arrivals.
import sys, json
sys.path.insert(0, '.')
from accel import Acc, Halt
class D(Acc):
    def __init__(s,*a,**k):
        super().__init__(*a,**k); s.ent=[]; s.mx=0
    def step(s):
        h0=s.h; r=super().step(); c=s.c
        if s.h>h0:
            if s.h>s.mx and c.get(s.h,0): s.mx=s.h
            if c.get(s.h,0) and not c.get(h0,0):
                mx=max(c) if s.h> s.mx-3 or True else 0
                p=s.h
                while c.get(p,0): p+=1
                if p>mx:
                    lo=min(c)
                    (s.q!=5) and s.ent.append((s.t,'ABCDEF'[s.q],p-s.h,s.base,''.join(str(c.get(x,0)) for x in range(max(lo,s.h-200),s.h))))
            elif not c.get(s.h,0) and s.h>max(c,default=0):
                s.ent.append((s.t,'end-'+'ABCDEF'[s.q],0,s.base,''))
        return r
a=D(log=lambda *x:None)
try: a.main(tmax=float(sys.argv[1]))
except Halt as h: print('HALT',h)
json.dump(dict(ent=a.ent,events=a.events),open(sys.argv[2],'w'))
print(len(a.ent),len(a.events),a.t, a.direct)
