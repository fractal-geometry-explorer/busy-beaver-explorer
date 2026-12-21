import sys
from round import T
from parse import parse
# run from blank to round R (K events), then print tape at each C-entry until next K
R=int(sys.argv[1])
tape={};pos=0;s='A';lo=0;hi=0;K=0;last=0;t=0
def show(tag):
  w=''.join(str(tape.get(i,0)) for i in range(lo,hi+1))
  print(tag,t,s,pos-lo, w[:pos-lo]+'['+s+']'+w[pos-lo:])
while True:
  b=tape.get(pos,0); tr=T[(s,b)]; tape[pos]=tr[0]; last=pos; pos+=tr[1]; s=tr[2]; t+=1
  if pos<lo: lo=pos; K+=1
  hi=max(hi,pos)
  if K>=3*R and K< 3*R+3:
    if pos==last+1 and s=='C': show('Centry')
  if K==3*R+3: show('K'); break
