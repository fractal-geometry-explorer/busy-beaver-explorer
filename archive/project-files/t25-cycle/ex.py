import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import Config, run, canon, TouchContext, NeedSplit, Halted, same_config
from bbtools.machine import Machine
M=Machine.parse("1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC")
def show(c):
    l=canon(c.left); r=canon(c.right)
    return ' '.join(map(str,l))+' %s> '%'ABCDEF'[c.state]+' '.join(map(str,r))+'   [%s]'%c.steps
def explore(s, end=None, maxm=20000, every=None, pred=None):
    c=Config.parse(s); tr=[]
    e=Config.parse(end) if end else None
    seen=[]
    def stop(cf):
        if pred and pred(cf): seen.append(show(cf))
        return e is not None and cf.state==e.state and not cf.steps.is_zero() and same_config(cf,e)
    try:
        f=run(M,c,stop,max_moves=maxm,rotate=True)
        for x in seen: print('  .',x)
        print('REACHED',show(f)); return f
    except (TouchContext,NeedSplit,Halted,RuntimeError) as ex:
        for x in seen: print('  .',x)
        print(type(ex).__name__, ex); print('  last:',show(c)); return None
if __name__=='__main__':
    explore(sys.argv[1], sys.argv[2] if len(sys.argv)>2 and sys.argv[2] else None)
