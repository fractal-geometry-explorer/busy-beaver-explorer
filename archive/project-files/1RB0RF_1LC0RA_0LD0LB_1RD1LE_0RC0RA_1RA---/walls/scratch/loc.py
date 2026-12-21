import sys
sys.path.insert(0,'/home/user/bbe/tools/py'); sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/py')
from bbtools.symtm import Config, run, TouchContext, canon
from gen_cycle import m
def go(s):
    c=Config.parse(s)
    try: run(m,c,lambda c: False, max_moves=10**6); r='nostop'
    except TouchContext as e: r='touch'
    return c,r
def show(c,r):
    print(r,c.steps,'ABCDEF'[c.state]); print('  L:',' '.join(map(str,c.left))); print('  R:',' '.join(map(str,c.right)))
if __name__=='__main__':
    c,r=go(sys.argv[1]); show(c,r)
