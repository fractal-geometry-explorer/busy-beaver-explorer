import sys
from loc import *
from bbtools.symtm import Rep, run, TouchContext
from gen_cycle import ltoks, S
from gen_wallcycle import strip_unroll
def endswith(toks,word):
    try: strip_unroll(toks,word); return True
    except Exception: return False
def strip_units(t,unit):
    t=list(t); n=0
    while True:
        if t and isinstance(t[-1],Rep) and tuple(t[-1].word)==unit: t.pop(); n+=1; continue
        if len(t)>=2 and tuple(t[-2:])==unit and not any(isinstance(x,Rep) for x in t[-2:]): t=t[:-2]; n+=1; continue
        return t,n
def is_anchor(left):
    try: l=list(strip_unroll(left,S['R2L2']))
    except Exception: return False
    l,_=strip_units(l,(0,1)); l,_=strip_units(l,(1,0))
    if len(l)>=4 and l[-4:]==[1,1,0,0]: return True
    return len(l)>=4 and l[-3:]==[1,0,0] and isinstance(l[-4],Rep) and tuple(l[-4].word)==(0,1)
if __name__=='__main__':
    PK='1101010'
    c=Config.parse(sys.argv[1]); N=int(sys.argv[2]); seen=[0]
    def f(c):
        if c.state==0 and is_anchor(c.left[1:]):
            seen[0]+=1
            print(f'  anchor#{seen[0]} steps {c.steps}\n    L: {ltoks(c.left)}\n    R: {ltoks(c.right)}')
            if seen[0]>=N: return True
        return False
    try: run(m,c,f,max_moves=10**6); print('stopped')
    except TouchContext: print('touch','ABCDEF'[c.state]); print(' L:',ltoks(c.left)); print(' R:',ltoks(c.right))
