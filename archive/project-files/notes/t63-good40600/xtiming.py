import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/py')
from rsim import Sim
N=float(sys.argv[1]); TH=int(sys.argv[2])
s=Sim(); s.st=3; trip=0; worst={}
cnt=0
while s.steps<N:
    if s.at_left():
        trip+=1
        if trip>100:
            r=s.runs()
            xs=r[2::2]
            for k in range(min(1,len(xs)-1)):
                a,b=xs[k],xs[k+1]
                if a<TH and b<TH:
                    cnt+=1
                    if cnt<=40: print(trip,s.steps,'x%d,x%d'%(k+1,k+2),a,b,r[:12],flush=True)
    s.step()
print('pairs',cnt,'trips',trip)
