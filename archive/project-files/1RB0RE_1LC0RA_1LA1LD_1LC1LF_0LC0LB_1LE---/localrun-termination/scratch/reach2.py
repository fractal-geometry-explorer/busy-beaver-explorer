import sys, itertools
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, tail_cells
from phig import blocks
from collections import Counter
def run(tl,W=4):
    cells=[0,1]*W+[1,1]+tail_cells(tl)+[0]*40
    last=max(i for i,c in enumerate(cells) if c==1)
    pos=2*W; st=1; mx=pos
    while True:
        a=cells[pos]
        if st==5 and a==1: return 'halt',mx-last,None
        t=T[(st,a)]; cells[pos]=t[0]; pos+=t[1]; st=t[2]; mx=max(mx,pos)
        if pos<0:
            last2=max(i for i,c in enumerate(cells) if c==1)
            rr=cells[1:]; a=0
            while rr[a]==1: a+=1
            return 'exit',mx-last,last2-last,a,blocks(rr[a:])
C=Counter()
for L in range(0,7):
  for tl in itertools.product(range(0,5),repeat=L):
    if tl and tl[-1]==0: continue
    r=run(list(tl))
    if r[1]>=1: print(tl,r)
