import sys, random, itertools
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, tail_cells
def first_cross(k,tl,d,maxsteps=10**6):
    """state and right cells (d) when the head first reaches the last cell of the token left of the terminator."""
    pad=50
    cells=[0,1]+[1,0]*k+[1,1]+tail_cells(tl)
    tape=[0]*pad+cells+[0]*400
    pos,st=pad,3
    ts=pad+2+2*k+2
    bounds=[];p=ts
    for b in tl: bounds.append(p); p+=1+b
    idx=0
    while idx<len(tl) and tl[idx] in (1,2): idx+=1
    sep=bounds[idx] if idx<len(tl) else p
    reached=False; maxpos=0
    for i in range(maxsteps):
        if pos==sep and st==0: reached=True
        if reached and pos==sep-1:
            return st,tuple(tape[sep:sep+d]),i
        tr=T[(st,tape[pos])]
        if tr is None: return 'halt-in-terminator',None,i
        tape[pos]=tr[0]; pos+=tr[1]; st=tr[2]
if __name__=='__main__':
    d=int(sys.argv[1])
    res={}
    for term in [[],[0],[0,1],[0,2],[0,3],[0,0],[0,5,4],[3],[4],[5],[6],[7],[3,1],[3,2],[3,0,2]]:
        for w in ([1],[2],[1,2],[2,1],[1,1],[2,2]):
            tl=[2]+w+term
            r=first_cross(30,tl,d)
            res.setdefault(tuple(term),set()).add(r[:2])
    for t,v in res.items(): print(t,v)
