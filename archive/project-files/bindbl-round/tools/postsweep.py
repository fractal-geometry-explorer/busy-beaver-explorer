import sys
from round import T
R0=int(sys.argv[1]); off=4
tape={};pos=0;s='A';lo=0;K=0;base=None;state=0
while K<3*(R0+1):
  b=tape.get(pos,0); tr=T[(s,b)]; tape[pos]=tr[0]; last=pos; pos+=tr[1]; s=tr[2]
  if pos<lo:
    lo=pos; K+=1
    if K%3==0: base=pos; state=0
    if K==3*R0+3: 
      print('K   ', ''.join(str(tape.get(i,0)) for i in range(pos+1,pos+140)))
  if base is not None and K//3==R0:
    if last==base+off and pos==base+off+1 and s=='C': state=1
    if state==1 and last==base+off+1 and pos==base+off and s=='C':
      hi=max(i for i in tape if tape[i])
      print('post', ''.join(str(tape.get(i,0)) for i in range(base+1,base+140))); state=2
    if state==0 and last==base+off and pos==base+off+1 and s=='A' and False: pass
  if K==3*R0 and base is not None and state==0 and pos==base+1 and last==base:
    pass
