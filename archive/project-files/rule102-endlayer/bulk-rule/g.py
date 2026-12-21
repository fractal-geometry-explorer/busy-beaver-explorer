import sys
sys.path.insert(0,'/home/user/repo/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlayer import *
from endlaws import FastModel
M=FastModel(MACHINES[0])
def G(s): 
    r=M.G(parse(s) if isinstance(s,str) else s); return r
def show(s,n=6,bits=None):
    t=parse(s)
    for i in range(n):
        U=M.G(t)
        print(fmt(t),' -> ',fmt(U))
        if isinstance(U,str): return
        b=bits[i] if bits else 0
        t=split(U,b)
if __name__=='__main__':
    for a in sys.argv[1:]: print(a,'->',fmt(G(a)))
