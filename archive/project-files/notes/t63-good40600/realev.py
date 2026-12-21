import sys
from absgame import *
import absgame
def events(N, trips=None):
    s=Sim(); s.st=3; trip=0; inside=False; out=[]
    while s.steps<N:
        if s.at_left():
            trip+=1
            if trips is None or trip in trips: out.append((trip,s.steps,'TRIP',key_of(bruns(s),'TRIP')[1]))
            inside=False
        rr=bruns(s); w=wall_index(rr)
        if w is not None:
            wl=sum(n for _,n in rr[:w])+s.lo
            deep = s.pos>=wl+OFF+6
            if deep and not inside and s.st in (0,1,4):
                if trips is None or trip in trips: out.append((trip,s.steps,'EXIT',key_of(rr,'EXIT')[1]))
            inside=deep
        if not s.step(): break
    return out
if __name__=='__main__':
    for e in events(float(sys.argv[1]), set(range(int(sys.argv[2]),int(sys.argv[3])))): print(e)
