import sys
from psim import *
choices = eval(sys.argv[1])
S = first_restart(); L0 = [x[:] for x in S.L]
W = []
for c in choices:
    if c == 'T': W += [x[:] for x in TAIL]
    elif c == 'END': break
    else: W += [[0, c], [1, 6]]
S.R = (W[::-1]) + S.R
def show(R): return [(a, b if b < 10**7 else 'B%d' % (b.bit_length())) for a, b in R[::-1][:40]]
print('W0', show(S.R))
for r in range(4):
    x = run_round(S, maxm=10**7)
    print(r, x, 'L==L0', S.L == L0, parseW(S.R[::-1])[1])
    print('   W', show(S.R))
    if x[0] != 'restart': 
        print('   L tail', S.L[-20:], 'state', S.s, 'head', S.h); break
