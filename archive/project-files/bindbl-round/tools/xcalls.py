import sys
from round import T
from parse import parse
# For rounds R..R+n, log the sequence of entries into X = tape after the first letter (cell offset b+1 from K cell)
R0,n,off=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
tape={};pos=0;s='A';lo=0;K=0
seq=[];base=None
while K<3*(R0+n):
  b=tape.get(pos,0); tr=T[(s,b)]; tape[pos]=tr[0]; last=pos; pos+=tr[1]; s=tr[2]
  if pos<lo:
    lo=pos; K+=1
    if K%3==0:
      if base is not None and K//3>R0: print(K//3-1, ' '.join(seq))
      base=pos; seq=[]
  if base is not None:
    if last==base+off and pos==base+off+1: seq.append('>'+s)
    if last==base+off+1 and pos==base+off: seq.append('<'+s)
