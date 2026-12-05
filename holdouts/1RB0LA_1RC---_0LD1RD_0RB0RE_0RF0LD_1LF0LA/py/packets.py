#!/usr/bin/env python3
"""Epoch structure of 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA by jump simulation.

Uses the jump simulator of the G13 holdout 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA (busycoq/jumpsim.py: RLE
simulation, uniform runs crossed in one step, counter jumps by busycoq's count_maxQ; its jumps were replayed by plain
simulation for this machine too). A "macro" is one loop iteration of that simulator.

  packets.py restarts MAXMACRO   print the tape right of the head at every restart, gaps written 2^k-c
  packets.py nearmiss MAXMACRO   every time C reads a 1 with a 0 to its right (the only way to a halt is C>1 0 1,
                                  lean/HaltIff.lean halts_iff_crit2): how many 0s follow, and where it happened
  packets.py laws MAXMACRO       check the descent law, the trail-block law and the restart word

restarts 2e7 takes ~10 s, nearmiss 2e9 ~25 min.
"""
import os
import sys

TM = '1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA'
mode, MAX = sys.argv[1], int(float(sys.argv[2]))
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(here, '..', '..', '1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA', 'busycoq', 'jumpsim.py')
sys.argv = ['jumpsim.py', TM, '0']
exec(open(src).read().split('lastn = -1')[0])


def short(g):
    """2^k-c or 2^k+c for gap lengths near a power of 2."""
    if g < 64:
        return str(g)
    k = g.bit_length()
    if 2 ** k - g < 10 ** 4:
        return f'2^{k}-{2 ** k - g}'
    if g - 2 ** (k - 1) < 10 ** 4:
        return f'2^{k - 1}+{g - 2 ** (k - 1)}'
    return f'~2^{k}'


def right_word():
    out = []
    for a, b in R[::-1]:
        out.append(short(b) if a == 0 else ('|' if b == 6 else f'[1^{b}]'))
    return ' '.join(out)


def zeros_ahead():
    """0s right of the head before the next 1 (None: blank forever)."""
    if not R:
        return None
    if R[-1][0] == 0:
        return R[-1][1] if len(R) > 1 else None
    return 0


P1 = [[0, 6], [1, 6], [0, 6], [1, 9], [0, 1], [1, 7]]  # 0^6 1^6 0^6 1^9 0 1^7 right of the head
macro = 0
lastn = 0
prevpure = False
st = dict(restarts=0, restart_word_ok=0, pure_descents=0, descent_wall_ok=0, later_descents=0, trail_ok=0, Cread1=0, Cread1_zero_next=0)
near = {}
while macro < MAX:
    macro += 1
    if s == 2 and h == 0:
        if try_jump():
            word, d0, tp, zi = parse_rect()
            n = len(word) + 1
            if lastn == 2 and n == 3:
                st['restarts'] += 1
                if h == 0 and [list(x) for x in R[::-1][:6]] == P1:
                    st['restart_word_ok'] += 1
                if mode == 'restarts':
                    print(macro, 'RESTART  0 ' + right_word(), flush=True)
            if n == lastn - 1 and all(x == 2 for x in word[:-1]) and word[-1:] in ([2], []):
                # pure descent: the counter is 1 2^(n-1)
                st['pure_descents'] += 1
                wall = L[zi - 1][1]
                st['descent_wall_ok'] += wall == 2 ** (2 * n + 1) - 3 * n - 6
                if prevpure:  # the block left behind by the previous (pure) level: 1^(2^(2n+3)) 0 1^2 0
                    st['later_descents'] += 1
                    st['trail_ok'] += zi >= 5 and L[zi - 5] == [1, 2 ** (2 * n + 3)]
                prevpure = True
            elif n != lastn:
                prevpure = False
            lastn = n
            continue
    t = T[(s, h)]
    if t is None:
        print('HALT at macro', macro)
        break
    if s == 2 and h == 1:
        st['Cread1'] += 1
        za = zeros_ahead()
        if za != 0:
            st['Cread1_zero_next'] += 1
            key = za if za is None or za < 16 else '16+'
            near[key] = near.get(key, 0) + 1
            if mode == 'nearmiss' and za is not None and za < 16:
                print(macro, 'C>1 then', za, 'zeros; left of head', ' '.join(f'{a}^{b}' for a, b in L[-12:]), flush=True)
    w, d, nq = t
    if nq == s:
        a, b = (R, L) if d == 1 else (L, R)
        cnt = 1
        if a and a[-1][0] == h:
            cnt += a[-1][1]
            a.pop()
        push(b, w, cnt)
        h = pop1(a)
        continue
    if d == 1:
        push(L, w, 1)
        h = pop1(R)
    else:
        push(R, w, 1)
        h = pop1(L)
    s = nq
print('macro', macro, 'jumps', jumps, st)
if mode == 'nearmiss':
    print('C>1 followed by k 0s then a 1 (None = blank forever):', dict(sorted(near.items(), key=str)))
