import sys
from loc import *
from bbtools.symtm import run
from gen_cycle import ltoks, S
from gen_wallcycle import strip_unroll
def endswith(toks,word):
    try: strip_unroll(toks,word); return True
    except Exception: return False
c=Config.parse(sys.argv[1])
def f(c):
    if c.state==0 and endswith(c.left[1:],S['R2L2']): print('A*',ltoks(c.left),'|',ltoks(c.right))
    return False
try: run(m,c,f,max_moves=10**6)
except Exception as e: print(type(e).__name__)
print('ABCDEF'[c.state],ltoks(c.left),'|',ltoks(c.right))
