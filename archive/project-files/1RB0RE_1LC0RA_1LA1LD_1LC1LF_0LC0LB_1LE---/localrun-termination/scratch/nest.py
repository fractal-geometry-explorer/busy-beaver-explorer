import sys, random, itertools
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, tail_cells
from collections import Counter
def run(tl,W=4):
    cells=[0,1]*W+[1,1]+tail_cells(tl)+[0]*40
    orig=list(cells)
    pos=2*W; st=1; n=0; nests=[]
    while True:
        a=cells[pos]
        if st==5 and a==1: return 'halt',nests
        # nested start detection: state B at pos with cells[pos-8:pos]==0101 0101 and cells[pos:pos+2]==1,1, pos>2W
        if st==1 and pos>2*W and pos>=8 and cells[pos-8:pos]==[0,1]*4 and cells[pos]==1 and cells[pos+1]==1:
            # is the tail beyond pos+2 original?
            same = cells[pos+2:]==orig[pos+2:]
            # also: count original tail token boundary alignment
            nests.append((n,pos,same))
        t=T[(st,a)]; cells[pos]=t[0]; pos+=t[1]; st=t[2]; n+=1
        if pos<0: return 'exit',nests
C=Counter(); ex={}
rnd=random.Random(3)
for it in range(int(sys.argv[1])):
    L=rnd.randint(1,30)
    tl=[rnd.choice((1,2,1,2,0,3,4,5,6,7)) for _ in range(L)]
    while tl and tl[-1]==0: tl.pop()
    o,ns=run(tl)
    key=(len(ns), tuple(s for _,_,s in ns))
    C[key]+=1; ex.setdefault(key,tl)
for k,v in sorted(C.items()): print(v,k, ex[k] if v<50 else '')
