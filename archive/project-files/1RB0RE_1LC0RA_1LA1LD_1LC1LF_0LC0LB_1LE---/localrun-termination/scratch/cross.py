import sys, random, itertools
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, tail_cells
from collections import Counter
def run(tl,W=4):
    cells=[0,1]*W+[1,1]+tail_cells(tl)+[0]*40
    pos=2*W; st=1; front=pos; cr=Counter(); worst=0; n=0
    while True:
        a=cells[pos]
        if st==5 and a==1: return worst,'halt'
        t=T[(st,a)]; cells[pos]=t[0]; np=pos+t[1]; st=t[2]; n+=1
        b=min(pos,np); cr[b]+=1
        pos=np
        if pos<front:
            front=pos
            worst=max(worst,max(cr.values())); cr=Counter()
        if pos<0: return worst,'exit'
rnd=random.Random(2); W=Counter()
for it in range(int(sys.argv[1])):
    L=rnd.randint(0,40)
    tl=[rnd.choice((1,2,1,2,0,3,4,5)) for _ in range(L)]+[rnd.choice([3,4,5,6,7])]
    w,o=run(tl); W[w]+=1
print(sorted(W.items()))
