# The frozen left part of 1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE (run from py/roundmodel).
# For prefixes pi of the left part that every round from 100 to 2,000 leaves unchanged, a bounded symbolic run of
# the machine (model.sym, the rest X opaque) gives the round law  P(pi X) = pi V^b P V^a X  (ops in time order:
# a calls, then the port, then b calls).   python3 frozen.py
from model import *
M={'D':'1110','o':'01110','0':'000','1':'010'}
P80='DoDoD1oDooDD1o1oo0oooDoooooooooooDoooooooooooooDoooo1D1oD1oD1ooooo1ooD1ooooD1ooo'
for k in [8,12,22,34,48,60,80]:
    pre=P80[:k]; w=''.join(M[c] for c in pre)
    r=sym('110'+w,lim=10**8)
    o=''.join(r[2]); i=o.index('P')
    print(k, pre, 'kept' if ''.join(tok(r[0]))==w else 'CHANGED', 'a =',i,'b =',len(o)-i-1,'ports =',o.count('P'))
