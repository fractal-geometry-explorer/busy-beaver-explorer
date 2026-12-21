# write the restart config for W (choices) as a plain string: left part, state, head symbol, right part
import sys
from psim import *
choices = eval(sys.argv[1])
S = first_restart()
W = []
for c in choices:
    if c == 'T': W += [x[:] for x in TAIL]
    elif c == 'END': break
    else: W += [[0, c], [1, 6]]
S.R = (W[::-1]) + S.R
def runs(rs): return ''.join(str(a) * b for a, b in rs)
print(runs(S.L)); print('ABCDEF'[S.s]); print(S.h); print(runs(S.R[::-1]))
