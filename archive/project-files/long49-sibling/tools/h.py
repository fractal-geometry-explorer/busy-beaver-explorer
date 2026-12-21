import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/recent-proofs/tools/long49-port')
from call import parse, call
S=parse('1RB0RC_1LD1RE_0LE0LD_1LC0LD_0RA0RF_1RA---')
L=parse('1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---')
def B(s): return [int(c) for c in s]
def St(w): return ''.join(map(str,w)) if isinstance(w,list) else str(w)
def run(T,w,k):
    w=B(w) if isinstance(w,str) else w
    for _ in range(k):
        w=call(T,w)
        if not isinstance(w,list): return w
    return w
