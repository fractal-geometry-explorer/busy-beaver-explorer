import re,ast
from kp import expand
from tok import tokl
from model import tm
T={'t0':'1000','t1':'1100','t2':'0100','z0':'0','z1':'1'}
def halts(L,R,maxn=3*10**6):
    tape=bytearray(1<<22); off=1<<21; 
    for i,ch in enumerate(L): tape[off-len(L)+i]=int(ch)
    for i,ch in enumerate(R): tape[off+i]=int(ch)
    p=off; s='A'
    for n in range(maxn):
        tr=tm[(s,tape[p])]
        if tr is None: return n
        w,d,ns=tr; tape[p]=w; p+=d; s=ns
    return None
