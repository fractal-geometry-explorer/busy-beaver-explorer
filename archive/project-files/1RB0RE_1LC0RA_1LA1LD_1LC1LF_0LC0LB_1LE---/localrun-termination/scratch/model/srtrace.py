"""Concrete sweep-run tracer: SR(p) with direct children marked."""
import sys, random
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, tail_cells
S='ABCDEF'
def is_start(tape,h,st):
    if st!=0 or h<1 or tape[h-1]!=1: return False
    r=tape[h:h+4]
    return r[:3]==[0,1,0] or r==[0,1,1,0]
def run_sr(tape,p,st=0,fuel=10**7):
    """run from head p state st until the head moves left of p. returns (exit_state|'halt', steps, children list)."""
    h=p; n=0; kids=[]; first=True
    while n<fuel:
        if not first and h>p and is_start(tape,h,st):
            s,k,_=run_sr(tape,h,st)
            kids.append((h-p,s,k)); n+=k
            if s=='halt': return 'halt',n,kids
            h=h-1; st=S.index(s)
            continue
        first=False
        tr=T[(st,tape[h])]
        if tr is None: return 'halt',n,kids
        tape[h]=tr[0]; h+=tr[1]; st=tr[2]; n+=1
        if h<p: return S[st],n,kids
        if h>=len(tape)-2: raise Exception('right')
    raise Exception('fuel')
def sr(tok,Y,pad=80):
    tape=[1,1,1]+[0]+[1]*tok+tail_cells(Y)+[0]*pad
    r=run_sr(tape,3)
    return r, tape
if __name__=='__main__':
    rnd=random.Random(1)
    import collections
    mx=collections.Counter()
    for it in range(3000):
        Y=[rnd.choice((0,1,1,2,2,3,4,5,6)) for _ in range(rnd.randint(0,10))]
        tok=rnd.choice((1,2))
        (s,n,kids),tape=sr(tok,Y)
        glue=n-sum(k[2] for k in kids)
        L=len(tail_cells(Y))+tok+1
        mx[(len(kids)>0)]+=1
        if it<12: print(tok,Y,s,n,'glue',glue,'kids',[(o,e) for o,e,_ in kids])
