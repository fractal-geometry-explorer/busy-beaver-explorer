import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, tail_cells
tl=eval(sys.argv[1]); a=int(sys.argv[2]); b=int(sys.argv[3])
W=4
cells=[0,1]*W+[1,1]+tail_cells(tl)+[0]*20
pos=2*W; st=1
for n in range(b+1):
    if n>=a:
        s=''.join(map(str,cells)); print(f'{n:4d} '+s[:pos]+'['+'ABCDEF'[st]+']'+s[pos:])
    t=T[(st,cells[pos])]
    if t is None: print('HALT'); break
    cells[pos]=t[0]; pos+=t[1]; st=t[2]
    if pos<0: print('exit'); break
