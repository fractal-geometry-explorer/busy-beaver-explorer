import sys, itertools
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, tail_cells
def run(tl,W=4):
    cells=[0,1]*W+[1,1]+tail_cells(tl)+[0]*60
    pos=2*W; st=1; mx=pos; n=0
    while True:
        a=cells[pos]
        if st==5 and a==1: return ('halt',n,mx)
        t=T[(st,a)]; cells[pos]=t[0]; pos+=t[1]; st=t[2]; n+=1; mx=max(mx,pos)
        if pos<0: return ('ex',n,mx)
from collections import Counter
res=Counter()
for L in range(0,9):
  for pre in itertools.product((1,2),repeat=L):
    for stop in (0,3,4,5,6):
      tl=list(pre)+[stop]+[7,1]
      out,n,mx=run(tl)
      endpre=2*4+2+sum(t+1 for t in pre)  # index of the stopping block's 0
      res[(stop,mx-endpre)]+=1
for k in sorted(res): print(k,res[k])
print('---')
for L in range(0,9):
  for pre in itertools.product((1,2),repeat=L):
    for stop in (0,4,5):
      tl=list(pre)+[stop]+[7,1]
      out,n,mx=run(tl)
      endpre=2*4+2+sum(t+1 for t in pre)
      if mx-endpre>5 and L<6: print(pre,stop,out,n,mx-endpre)
