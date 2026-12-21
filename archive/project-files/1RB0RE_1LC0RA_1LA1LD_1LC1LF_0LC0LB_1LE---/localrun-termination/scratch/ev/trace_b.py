import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, tail_cells
S='ABCDEF'
tl=eval(sys.argv[1]); W=4
cells=[0,1]*W+[1,1]+tail_cells(tl)+[0]*30
pos=2*W; st=1; stack=[]; sweep_next=None; n=0; show=0
def pr(tag=''):
    s=''.join(('['+S[st]+']' if i==pos else '')+str(c) for i,c in enumerate(cells[:60]))
    print(f'{n:5d} {tag:10s} {s}')
while n<5000:
    a=cells[pos]
    if st==5 and a==1: pr('HALT'); break
    if st==0 and a==0 and cells[pos+1]==1 and (cells[pos+2]==0 or (cells[pos+2]==1 and cells[pos+3]==0)):
        if pos!=sweep_next:
            stack.append(pos); pr('SR@%d d%d'%(pos,len(stack)-1))
        sweep_next = pos+2 if cells[pos+2]==0 else pos+3
    tr=T[(st,a)]; cells[pos]=tr[0]; pos+=tr[1]; st=tr[2]; n+=1
    if show>0: pr(); show-=1
    while stack and pos<stack[-1]:
        p=stack.pop(); pr('exit%d %s'%(p,S[st]))
        if S[st]=='B': show=30
    if pos<0: pr('EXIT'); break
