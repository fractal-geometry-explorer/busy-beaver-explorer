# trace the end of round 0 of the real run: plain steps from the moment the counter has 1 digit (D3) until the restart
from psim import *
S = first_restart(); L0 = [x[:] for x in S.L]
def runs(rs, rev=False):
    xs = rs[::-1] if rev else rs
    return ' '.join(('1' if a else '0') + ('^%d' % b if b > 1 else '') for a, b in xs)
# advance to the RecT TL:|3 (n = 1, d0 = 3)
while True:
    S.step()
    if S.s == 2 and S.h == 0:
        p = S.parse_rect()
        if p and len(p[0]) == 0 and p[1] == 3 and S.macro > 2000: break
print('macro', S.macro, 'L:', runs(S.L[-30:]), '| C', S.h, '|', runs(S.R, True)[:200])
lastS = None
for i in range(4000):
    st = S.step()
    # print when direction changes at the far left or right? print every time state A reads at far left
    if S.s == 0 and (not S.L or len(S.L) <= 2):
        print('A near left end at macro', S.macro, 'L:', runs(S.L), '| h', S.h, '|', runs(S.R, True)[:200]); break
prev = None
for i in range(200000):
    S.step()
    if S.s == 2 and S.h == 0:
        p = S.parse_rect()
        if p:
            print('RecT', S.macro, fmt(*p[:3]), 'L:', runs(S.L), '| R:', runs(S.R, True)[:120])
            if len(p[0]) == 2: break
    if len(S.L) <= 1 and S.s != prev:
        print('left end', S.macro, 'ABCDEF'[S.s], 'L:', runs(S.L), 'h', S.h, '| R:', runs(S.R, True)[:120])
    prev = S.s
