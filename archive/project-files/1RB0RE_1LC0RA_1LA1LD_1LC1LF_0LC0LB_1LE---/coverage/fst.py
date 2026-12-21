"""Left-moving transducer of the end of a phase: macro states (q, W), head on the last cell of the left part."""
import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T
TOK={1:(1,0),2:(1,1,0)}
class Over(Exception): pass
def macro(q,W,tau,d):
    cells=list(TOK[tau])+list(W)
    pos=len(TOK[tau])-1; st=q; n=0
    while pos>=0:
        if pos>=len(cells): raise Over((q,W,tau))
        tr=T[(st,cells[pos])]
        if tr is None: return ('halt',n)
        cells[pos]=tr[0]; pos+=tr[1]; st=tr[2]; n+=1
        if n>10000: raise RuntimeError
    return (st,tuple(cells[:d]),tuple(cells[d:]),n)
def explore(inits,d):
    seen={}; todo=list(inits)
    while todo:
        s=todo.pop()
        if s in seen: continue
        seen[s]={}
        for tau in (1,2):
            r=macro(s[0],s[1],tau,d)
            seen[s][tau]=r
            if r[0]!='halt': todo.append((r[0],r[1]))
    return seen
