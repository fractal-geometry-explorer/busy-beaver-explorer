import sys, random
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, tail_cells
from collections import Counter
S='ABCDEF'
def sr(tok, Y, pad=60):
    left=[1,1,1]
    cells=left+[0]+[1]*tok+tail_cells(Y)+[0]*pad
    p=len(left); pos=p; st=0; n=0
    while True:
        a=cells[pos]
        tr=T[(st,a)]
        if tr is None: return ('halt',n)
        cells[pos]=tr[0]; pos+=tr[1]; st=tr[2]; n+=1
        if pos<p: return (S[st], ''.join(map(str,cells[p:p+6])), n)
        if pos>=len(cells)-1: return ('RIGHT',)
C=Counter(); rnd=random.Random(1)
for it in range(20000):
    Y=[rnd.choice((0,1,2,3,4,5,6,7)) for _ in range(rnd.randint(0,8))]
    while Y and Y[-1]==0: Y.pop()
    r=sr(rnd.choice((1,2)),Y)
    C[r[:2]]+=1
for k,v in sorted(C.items()): print(v,k)
