import sys
sys.path.insert(0,'/home/user/bbe/tools/py'); sys.path.insert(0,'/home/user/w2')
from bbtools.symtm import Config, run, canon, Rep, Blank
from bbtools.machine import Machine
m=Machine.parse('1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---')
s=sys.argv[1]; NT=int(sys.argv[2])
c=Config.parse(s)
last=[None]; turns=[]
def vars_left(c):
    v=[]
    for x in c.left:
        if isinstance(x,Rep): v+=list(x.n.c)
    return v
def stop(c):
    # direction of next move
    sym=c.right[0] if isinstance(c.right[0],int) else None
    if sym is None: return False
    tr=m.table[c.state][sym]
    if tr is None: print('HALT!'); return True
    d=tr[1]
    if last[0]==-1 and d==1:
        vl=vars_left(c)
        turns.append((str(c.steps),'ABCDEF'[c.state],vl[-1] if vl else '-', ' '.join(map(str,canon(c.left)))[-120:]))
    last[0]=d
    return len(turns)>=NT
try: run(m,c,stop,max_moves=10**8)
except Exception as e: print('STOP',type(e).__name__,str(e)[:200])
# print only turns not at the far right (last var not 'c')
for t in turns:
    if t[2]!='c': print(t[0],t[1],'after var',t[2],'|',t[3])
