import sys,time
sys.path.insert(0,'.')
from walker import Walker
from loadfs import load,to_stacks
SRC='1RB1RA_1LC0RE_1LD1LB_1RA0LE_1RA0LF_0LB---'
fn,J=sys.argv[1],int(sys.argv[2])
Lr,Rr,mode=load(fn,J); L,R,side,q=to_stacks(Lr,Rr,mode)
w=Walker(SRC,L,0,R,ord(q)-65,B=int(sys.argv[3]) if len(sys.argv)>3 else 48)
w.cur=w.pop(side)
t=time.time()
r=w.run(maxiter=int(float(sys.argv[4])) if len(sys.argv)>4 else 10**7)
print(r,'steps ~10^%d'%(len(str(w.steps))-1),'naccel',w.naccel,'nstep',w.nstep,'%.1fs'%(time.time()-t),'state',chr(65+w.q),'stacks',len(w.S[0]),len(w.S[1]))
