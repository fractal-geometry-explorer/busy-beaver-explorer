import os
import sys,pickle
import absgame3 as G
from absgame import bruns
from rsim import Sim
seen=pickle.load(open('seen3_none.pkl','rb'))
N=float(sys.argv[1]); start=int(sys.argv[2]); XL=int(sys.argv[3]) if len(sys.argv)>3 else 40
s=Sim(); s.st=3; trip=0; inside=False; n=0; miss=0; act=False; ntr=0
while s.steps<N:
    if s.at_left():
        trip+=1; inside=False
        if trip>=start:
            rr=bruns(s)
            k=('TRIP',G.key_of(rr)); n+=1
            if k not in seen:
                miss+=1
                if miss<30: print('MISS',trip,s.steps,k,flush=True)
            act = len(rr)<3 or rr[1][1]<12 or rr[2][1]<XL
            ntr+=act
    if act and s.st in (0,1,4):
        rr=bruns(s); w=next((i for i in range(2,len(rr)) if rr[i][1]>=16),None)
        if w is not None:
            wl=sum(x for _,x in rr[:w])+s.lo
            deep=s.pos>=wl+G.OFF+6
            if deep and not inside:
                k=('EXIT',G.key_of(rr)); n+=1
                if k not in seen:
                    miss+=1
                    if miss<30: print('MISS',trip,s.steps,k,flush=True)
            inside=deep
    if not s.step(): print('HALT'); break
print('events',n,'missing',miss,'trips',trip,'trips fully checked',ntr)
