import sys
from loc import *
s=sys.argv[1]
c=Config.parse(s)
last=[1]
def stop(c):
    sym=c.right[0] if c.right and isinstance(c.right[0],int) else None
    if sym is None: return False
    tr=m.table[c.state][sym]
    if tr is None: print('HALT'); return True
    d=tr[1]
    if d!=last[0]:
        print(str(c.steps),'ABCDEF'[c.state],'L->R' if d==1 else 'R->L',' '.join(map(str,c.left))[-int(sys.argv[3]):],'|',' '.join(map(str,c.right))[:int(sys.argv[4])])
    last[0]=d
    return False
try: run(m,c,stop,max_moves=int(sys.argv[2]))
except Exception as e: print('STOP',type(e).__name__,e)
