import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, tail_cells
def trace(k,tl,off=4,width=40,n=5000):
    pad=10
    cells=[0,1]+[1,0]*k+[1,1]+tail_cells(tl)
    tape=[0]*pad+cells+[0]*60
    pos,st=pad,3
    base=pad+2+2*k+2-off
    started=False
    for i in range(n):
        if pos>=base: started=True
        if started:
            s=''.join(map(str,tape[base:base+width]))
            p=pos-base
            if p>=0: print(f"{i:4d} {s[:p]}{'ABCDEF'[st]}{s[p:]}")
            else: print(f"{i:4d} <{'ABCDEF'[st]} {s}"); 
        t=T[(st,tape[pos])]
        if t is None: print('HALT'); return
        tape[pos]=t[0]; pos+=t[1]; st=t[2]
        if started and pos<base-8: print('exit'); return
trace(30,eval(sys.argv[1]))
