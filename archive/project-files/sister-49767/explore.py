import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import Config, run, TouchContext, NeedSplit, Halted, canon
from bbtools.machine import Machine
M=Machine.parse('1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB')
HD=[[0,1,1,0,1,0,1],[0,1,1,0,1,1,1]]
def lits(tokens, n, side):
    """first n literal cells from the head side, or None"""
    out=[]
    seq = tokens[::-1] if side=='L' else tokens
    for t in seq:
        if isinstance(t,int): out.append(t)
        else: return out
        if len(out)>=n: return out
    return out
def is_visit(c):
    if c.state!=3 or c.steps.is_zero(): return False   # D
    r=lits(c.right,7,'R'); l=lits(c.left,2,'L')
    return r in HD and l==[0,0]
def explore(s, maxv=40, quiet=False):
    c=Config.parse(s)
    if not quiet: print('start:',c)
    out=[]
    for v in range(maxv):
        last=str(c.steps)
        try:
            c=run(M,c,lambda d: is_visit(d) and str(d.steps)!=last,rotate=True,max_moves=200000)
        except (TouchContext,NeedSplit,Halted,RuntimeError) as e:
            if not quiet: print('  stop:',type(e).__name__,str(e)[:200])
            out.append(('stop',type(e).__name__,str(e))); return out
        if not quiet: print(f'  visit {v}: steps {c.steps}  {c}')
        out.append(('visit',c.copy()))
    return out
        # nudge: one step so the predicate is false
if __name__=='__main__':
    explore(sys.argv[1], int(sys.argv[2]) if len(sys.argv)>2 else 40)
