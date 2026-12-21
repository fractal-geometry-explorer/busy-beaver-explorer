import sys,re
from loc import *
from findH import conc
from bbtools.symtm import Rep
GRE=re.compile(r'^100((?:01)*)(?:01){7}0((?:01)*)(?:01){5}011$')
c=Config.parse(sys.argv[1]); n=[0]
def stop(c):
    if c.state!=1 or c.steps.is_zero(): return False
    t=conc(c.left).lstrip('0')
    if t.endswith('011') and GRE.match(t):
        n[0]+=1; print('G#',n[0],c.steps,' '.join(map(str,c.right))[:150]); return n[0]>=int(sys.argv[2])
    return False
try: run(m,c,stop,max_moves=10**6); show(c,'G')
except Exception as e: print('STOP',type(e).__name__,e); show(c,'x')
