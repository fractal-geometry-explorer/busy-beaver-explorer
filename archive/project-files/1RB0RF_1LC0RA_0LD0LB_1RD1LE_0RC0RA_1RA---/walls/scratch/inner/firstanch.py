import sys; sys.path.insert(0,'/home/user/w5')
from mid import *
from hzparams import params
st=sys.argv[1]; envs=[eval(a) for a in sys.argv[2:]]
c=Config.parse(st)
def stopf(c):
    if c.state!=0: stopf.armed=True; return False
    if not stopf.armed: return False
    L=ltoks(c.left)
    return all(params(L,e) for e in envs)
stopf.armed=False
try: run(m,c,stopf,max_moves=10**7); print('stop')
except TouchContext: print('touch')
L=ltoks(c.left); print('ABCDEF'[c.state],L,'|',ltoks(c.right)); print(c.steps); print([params(L,e) for e in envs])
