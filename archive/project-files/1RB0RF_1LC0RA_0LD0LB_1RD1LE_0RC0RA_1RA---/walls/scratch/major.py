import sys
from loc import *
from bbtools.symtm import Rep
s=sys.argv[1]; PV=set(sys.argv[3].split(','))
c=Config.parse(s)
last=[1]; cnt=[0]
def hasv(lst):
    return any(isinstance(t,Rep) and (set(t.n.c)&PV) for t in lst)
def stop(c):
    sym=c.right[0] if c.right and isinstance(c.right[0],int) else None
    if sym is None: return False
    tr=m.table[c.state][sym]
    if tr is None: print('HALT'); return True
    d=tr[1]
    if d!=last[0]:
        if (d==-1 and not hasv(c.right)) or (d==1 and not hasv(c.left)):
            cnt[0]+=1
            print(f'--- {cnt[0]} {c.steps} {"ABCDEF"[c.state]} {"L->R" if d==1 else "R->L"}')
            print('   ',' '.join(map(str,c.left))[-int(sys.argv[4]):],' |',' '.join(map(str,c.right))[:int(sys.argv[4])])
            if cnt[0]>=int(sys.argv[2]): return True
    last[0]=d
    return False
try: run(m,c,stop,max_moves=10**6)
except Exception as e: print('STOP',type(e).__name__,e)
