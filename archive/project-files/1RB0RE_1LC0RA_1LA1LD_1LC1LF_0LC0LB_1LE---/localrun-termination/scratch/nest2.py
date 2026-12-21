import sys, random, itertools
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, tail_cells
from collections import Counter
def lastone(c): return max([i for i,x in enumerate(c) if x==1]+[-1])
def run(tl,W=4):
    cells=[0,1]*W+[1,1]+tail_cells(tl)+[0]*60
    endT=lastone(cells); startT=2*W+2
    pos=2*W; st=1; n=0; nests=[]; mx=0
    while True:
        a=cells[pos]; mx=max(mx,pos)
        if st==5 and a==1: return 'halt',nests,mx-endT
        if st==1 and pos>2*W and cells[pos-8:pos]==[0,1]*4 and cells[pos]==1 and cells[pos+1]==1:
            e=lastone(cells)
            nests.append((pos+2, e-endT, (e-(pos+2))-(endT-startT)))
        t=T[(st,a)]; cells[pos]=t[0]; pos+=t[1]; st=t[2]; n+=1
        if pos<0: return 'exit',nests,mx-endT
C=Counter(); ex={}; R=Counter()
rnd=random.Random(int(sys.argv[2]))
for it in range(int(sys.argv[1])):
    L=rnd.randint(1,40)
    tl=[rnd.choice((1,2,1,2,1,2,0,3,4,5,6,7)) for _ in range(L)]
    while tl and tl[-1]==0: tl.pop()
    o,ns,reach=run(tl)
    R[reach]+=1
    for (p,dend,dlen) in ns:
        C[(dend,dlen)]+=1; ex.setdefault((dend,dlen),tl)
print(sorted(R.items()))
for k,v in sorted(C.items()): print(v,k,ex[k])
