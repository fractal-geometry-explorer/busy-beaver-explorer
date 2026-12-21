import sys, random
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, tail_cells
from collections import Counter
S='ABCDEF'
def blocks(c):
    s=''.join(map(str,c)).rstrip('0'); return s
def run(tl, W=4, show=False):
    cells=[0,1]*W+[1,1]+tail_cells(tl)+[0]*80
    pos=2*W; st=1; n=0; stack=[]; sweep_next=None; pendingB=None; C=Counter()
    while True:
        a=cells[pos]
        if st==5 and a==1: return C
        if st==0 and a==0 and cells[pos+1]==1 and (cells[pos+2]==0 or (cells[pos+2]==1 and cells[pos+3]==0)):
            if pos!=sweep_next:
                if pendingB is not None:
                    C[('B-exit then new sweep at offset',pos-pendingB[0], pendingB[1])]+=1
                    if show: print('  new sweep at',pos,'after B-exit of run at',pendingB[0], blocks(cells[pendingB[0]-3:]))
                    pendingB=None
                stack.append([pos,len(stack)])
            sweep_next = pos+2 if cells[pos+2]==0 else pos+3
        tr=T[(st,a)]; cells[pos]=tr[0]; pos+=tr[1]; st=tr[2]; n+=1
        while stack and pos<stack[-1][0]:
            p,d=stack.pop()
            if S[st]=='B':
                pendingB=(p,d)
                if show: print('B-exit of run at',p,'depth',d,'tape from p-3:',blocks(cells[p-3:]))
            elif pendingB and pendingB[1]>len(stack): pass
        if pos<0: return C
if len(sys.argv)>1:
    run(eval(sys.argv[1]),show=True); sys.exit()
tot=Counter(); rnd=random.Random(2)
for it in range(5000):
    L=rnd.randint(1,14)
    tl=[rnd.choice((1,2,1,2,1,2,0,3,4,5,6,7)) for _ in range(L)]
    while tl and tl[-1]==0: tl.pop()
    tot+=run(tl)
print(tot)
