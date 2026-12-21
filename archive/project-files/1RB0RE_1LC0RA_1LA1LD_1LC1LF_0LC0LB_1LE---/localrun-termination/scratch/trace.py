import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, tail_cells
def trace(tl,W=4,maxs=100000,every_turn=True):
    cells=[0,1]*W+[1,1]+tail_cells(tl)+[0]*(len(tl)*4+40)
    pos=2*W; st=1; d0=None
    S='ABCDEF'
    for n in range(maxs):
        t=T[(st,cells[pos])]
        if t is None: print('HALT',n); return
        if pos<0: break
        if d0 is not None and t[1]!=d0 or n==0:
            s=''.join(map(str,cells[:pos]))+'['+S[st]+']'+''.join(map(str,cells[pos:]))
            print(f'{n:5d} '+s.rstrip('0'))
        d0=t[1]
        cells[pos]=t[0]; pos+=t[1]; st=t[2]
        if pos<0: print('exit left',S[st],n+1,''.join(map(str,cells)).rstrip('0')); return
trace(eval(sys.argv[1]))
