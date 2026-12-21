import sys
from psim import *
choices = eval(sys.argv[1])
S = first_restart()
W = []
for c in choices:
    if c == 'T': W += [x[:] for x in TAIL]
    else: W += [[0, c], [1, 6]]
S.R = W[::-1] + S.R
last = None
def sk(L, zi):
    return ' '.join(('1^' if a else '0^') + str(b) for a, b in L[max(0, zi-8):zi][::-1])
try:
  while True:
    S.step()
    if S.s == 2 and S.h == 0:
        p = S.parse_rect()
        if p:
            word, d0, tp, zi = p
            k = (len(word), tp)
            Rh = [(a, b) for a, b in S.R[::-1][:6]]
            if k != last or Rh[0][0] == 1 or (Rh and Rh[0][1] < 30):
                print(S.macro, fmt(word, d0, tp), '| l0:', sk(S.L, zi), '| R:', Rh)
            last = k
except Halt:
    print('HALT at macro', S.macro, 'state', 'ABCDEF'[S.s], 'L', S.L[-24:], 'R', S.R[::-1][:8])
