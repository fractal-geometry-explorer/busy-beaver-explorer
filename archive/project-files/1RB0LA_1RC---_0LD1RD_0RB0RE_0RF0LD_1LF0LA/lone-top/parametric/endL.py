from psim import *
S = first_restart()
def runs(rs): return ' '.join(('1' if a else '0') + ('^%d' % b if b > 1 else '') for a, b in rs)
for rnd in range(4):
    while True:
        S.step()
        if S.s == 2 and S.h == 0:
            p = S.parse_rect()
            if p and len(p[0]) == 0 and p[1] == 3 and S.macro > 2000 and (not S.R or S.R[-1][0] == 0):
                print('round', rnd, 'macro', S.macro, 'L:', runs(S.L)[:300], '| R:', runs(S.R[::-1][:6])); break
    run_round(S)
