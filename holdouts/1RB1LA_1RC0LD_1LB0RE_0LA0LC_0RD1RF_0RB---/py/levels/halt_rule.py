"""How halts happen in 1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB--- (README, "How a halt happens").

All tapes are snapshots: t = 110, D = 0 t^2 1 0 1 0, the head in E on the blank cell right of the tape.
 1. block tapes  t^10 D t^a D ... D t^e  that halt (found by random search), run cell by cell and by rle.Sim
 2. a fast marker next to a wall 1 1:   L 1 1 t^r 1 0 t^s D ... D t^e   halts after (r-1)/2 full rounds iff r is odd
 3. the same wall with a second frozen marker behind it:  1 1 t^r 0 t^q D ...  and  1 1 t^r 1 t^q D ...
Usage: python3 halt_rule.py        (about 20 s)
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rle import Sim, TR
from levelsim import to_stack

D = ['0', 2, '1', '0', '1', '0']
BLOCK_TAPES = [([10, 6, 9, 3, 4, 4], 610324), ([10, 2, 8, 6, 3, 6, 2], 669209),
               ([10, 3, 1, 3, 3, 8, 3, 5, 5], 651809), ([10, 3, 6, 2, 2, 5, 6, 2], 826360)]

def blocks(first, runs):
    tk = list(first)
    for a in runs: tk += D + [a]
    return tk

def plain(tk, limit):
    """cell by cell; the number of steps before the halt, or None"""
    s = "".join("110" * x if isinstance(x, int) else x for x in tk)
    T = {i: int(c) for i, c in enumerate(s)}; p = len(s); q = 4
    for n in range(limit):
        r = TR[q][T.get(p, 0)]
        if r is None: return n
        T[p] = int(r[0]); p += r[1]; q = r[2]
    return None

def rounds_to_halt(tk, maxrounds):
    """(full rounds, steps) before the halt, or None if there is none within maxrounds"""
    S = Sim(); S.L = to_stack(tk); S.R = []; S.q = 4; S.d = 1; n = 0
    while True:
        if S.step() == 'H': return n, S.steps
        if not S.R and S.d == 1 and S.q == 4:
            n += 1
            if n >= maxrounds: return None

def main():
    for ys, steps in BLOCK_TAPES:
        tk = blocks(ys[:1], ys[1:])
        a = plain(tk, 2 * 10**6); b = rounds_to_halt(tk, 10**5)
        print('block tape', ys, 'halts after', a, 'steps, in round', b[0] + 1)
        assert a == steps == b[1]
    n = 0
    for left in ([10] + D + [13], [10] + D + [40, '0'], [10] + D + [7, '1', 9]):
        for r in list(range(1, 21)) + [101, 102]:
            for s, runs in ((5, []), (34, [336]), (77, [51, 51])):
                x = rounds_to_halt(blocks(left + ['1', '1', r, '1', '0', s], runs + [3 * r + 50]), r + 40)
                assert (x is not None) == (r % 2 == 1), (left, r, s)
                if x: assert x[0] == (r - 1) // 2
                n += 1
    print('fast marker at a wall 1 1:', n, 'tapes, halt iff r is odd, after (r-1)/2 full rounds')
    for mark in '01':
        res = []
        for r in range(1, 13):
            x = rounds_to_halt(blocks([10] + D + [13, '1', '1', r, mark, 20], [51, 51, 241, 3]), 1000)
            res.append('%d:%s' % (r, 'halt in round %d' % (x[0] + 1) if x else '-'))
        print('wall 1 1 t^r', mark, 't^20 D t^51 D t^51 D t^241 D t^3, 1000 rounds:', ' '.join(res))

if __name__ == '__main__': main()
