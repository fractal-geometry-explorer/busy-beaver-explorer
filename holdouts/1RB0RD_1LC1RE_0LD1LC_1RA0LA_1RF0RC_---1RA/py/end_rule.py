# Symbolic overflow end rule (notes/defects.md, 7.3): run symtm from the wave header to the left context for r = 0..3.

import sys
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'tools', 'py'))
from bbtools import symtm
from bbtools.machine import Machine
m=Machine.parse('1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA')
def explore(s,maxm=2000):
    c=symtm.Config.parse(s)
    tr=[]
    def stop(cfg): return len(cfg.left)==1 and not cfg.steps.is_zero()
    try:
        f=symtm.run(m,c,stop,max_moves=maxm,trace=tr)
        return 'OK', f
    except Exception as e:
        return type(e).__name__, str(e)[:300]
for r in range(4):
    for k in (1,2,3):
        s='L A> 1 0 0 1 (1111)^n+1 '+'1'*r+' '+' '.join(['0 111111']*k)+' 0^inf'
        print(r,k,*explore(s))
print()
for r in range(4):
    print(r,*explore('L A> 1 0 0 1 (1111)^n+1 '+'1'*r+' (0111111)^k+1 0^inf'))
    print(r,*explore('L A> 1 0 0 1 (1111)^n+1 '+'1'*r+' 0 111111 (0111111)^k+1 0^inf'))
