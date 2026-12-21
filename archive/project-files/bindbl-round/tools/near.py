import sys
tm="1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE"
T={}
for i,g in enumerate(tm.split('_')):
  for b in (0,1):
    t=g[3*b:3*b+3]; T[(chr(65+i),b)]=None if t[2]=='-' else (int(t[0]),(1 if t[1]=='R' else -1),t[2])
a,b,depth=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
tape={};pos=0;s='A';lo=0
for t in range(b):
  if t>=a and pos-lo<=depth:
    print(t,pos-lo,s,''.join(str(tape.get(p,0)) for p in range(lo,lo+40)))
  bb=tape.get(pos,0);tr=T[(s,bb)]
  tape[pos]=tr[0];pos+=tr[1];s=tr[2];lo=min(lo,pos)
