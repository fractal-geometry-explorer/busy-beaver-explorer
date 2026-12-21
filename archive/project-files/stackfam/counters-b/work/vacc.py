# validate the Driver (with jumps) against plain rounds: run both, compare steps at matching round counts
import sys; sys.path.insert(0,'/tmp/w')
from leacc import Engine, first_visit
from accel import Driver
M,LQ,W,R=sys.argv[1],sys.argv[2],sys.argv[3],int(sys.argv[4]); T=int(sys.argv[5]) if len(sys.argv)>5 else 16
E=Engine(M,LQ,W,T=T,P=2,maxst=10**8)
c,st=first_visit(E)
D=Driver(E,c,st)
# plain reference list
ref={0:(c,st)}; cc=c; s=st
for i in range(1,R+1):
    r=E.raw(*cc); assert r[0]=='ok',(i,r); cc=r[1]; s+=r[2]; ref[i]=(cc,s)
chk=0
while D.rounds<R:
    D.step()
    if D.rounds in ref:
        assert ref[D.rounds]==(D.cfg,D.steps),(D.rounds,ref[D.rounds],D.cfg,D.steps); chk+=1
print('ok, checked',chk,'states, jumps',D.jumps,'jumped rounds',D.jumped_rounds,'final steps',D.steps)
