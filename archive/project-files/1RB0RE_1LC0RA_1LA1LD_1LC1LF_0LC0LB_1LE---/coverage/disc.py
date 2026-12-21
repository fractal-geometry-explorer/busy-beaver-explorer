import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, tail_cells
def run(k,tl,show=True,maxsteps=10**6):
    pad=50
    cells=[0,1]+[1,0]*k+[1,1]+tail_cells(tl)
    tape=[0]*pad+cells+[0]*200
    pos,st=pad,3
    ts=pad+2+2*k+2
    bounds=[];p=ts
    for b in tl: bounds.append(p); p+=1+b
    # separator of terminator: first block index (after leading) whose value not in (1,2)
    idx=0
    while idx<len(tl) and tl[idx] in (1,2): idx+=1
    sep=bounds[idx] if idx<len(tl) else p
    t0=None; front=None; out=[]
    lo=ts-4; hi=max(p+6, ts+40)
    for i in range(maxsteps):
        tr=T[(st,tape[pos])]
        if t0 is None and pos>=sep: t0=i; front=pos
        if t0 is not None and pos<front:
            front=pos
            if show:
                s=''.join(map(str,tape[lo:hi])); q=pos-lo
                print(f"{i:5d} {s[:q]}{'ABCDEF'[st]}{s[q:]}")
        if tr is None: print('HALT'); return
        tape[pos]=tr[0]; pos+=tr[1]; st=tr[2]
        if t0 is not None and pos<lo-3:
            s=''.join(map(str,tape[lo:hi])); print('exit', 'ABCDEF'[st], s); return
if __name__=='__main__':
    run(30,eval(sys.argv[1]))
