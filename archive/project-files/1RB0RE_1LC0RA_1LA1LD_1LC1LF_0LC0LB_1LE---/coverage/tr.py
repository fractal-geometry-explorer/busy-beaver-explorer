import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, tail_cells
def trace(k,m,tl,n=400,only_tail=True):
    pad=40
    cells=[0,1]+[1,0]*k+[1]*m+tail_cells(tl)
    tape=[0]*pad+cells+[0]*30
    pos,st=pad,3
    base=pad+2+2*k
    for i in range(n):
        if True:
            s=''.join(map(str,tape[pad-30:]))
            p=pos-(pad-30)
            print(f"{i:4d} {s[:p]}{'ABCDEF'[st]}{s[p:]}".rstrip('0'))
        t=T[(st,tape[pos])]
        if t is None: print('HALT'); return
        tape[pos]=t[0]; pos+=t[1]; st=t[2]
        if pos<3: print('left'); return
trace(8,2,[1,2,1,1],int(sys.argv[1]) if len(sys.argv)>1 else 300)
