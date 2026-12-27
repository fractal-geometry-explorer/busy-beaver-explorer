"""One round of 1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB computed without running it, and where that stops working.

A round starts at the cut `0 0 V`: state A on the first 0, blank tape on its left, V a word of runs of 1s. Two facts
turn the table into one to which the block method of the sibling 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC applies:

* C is entered only by A1 = 1LC, so it has a 1 on its right; on a 0 it goes 0RD, 1LB, 1LA: in effect C0 = 1LA.
* A head that leaves a block on the left in state B, after it came in B or E, finds a 1 there (what B and E leave
  behind when they enter) and comes straight back in E. After it came in F it finds a 0, as if it had left in C.

Then the left end sends the head on in B every time, and after the n-th time its cells are the binary digits of n, each
written twice, then `0 1`. Every run of odd length turns an eventually periodic word of states into another one.

The last step of a round, the way back of the head in state A, is run cell by cell. In round 14 it does not come
to an end in reach (4 million steps): the head turns back inside the digits of the left end and starts a new counter there, on top of the
old digits, which overflows and restarts (the nested bases of the README).

usage: python3 rounds.py [ROUNDS, default 13]    rounds from step 161,244, compared with the plain run
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', '1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC', 'py'))
import blocks as S  # noqa: E402
import rebuild as R  # noqa: E402

TNF = '1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB'
A, B, C, D, E, F = range(6)
TR = {(s, b): None if r[3 * b] == '-' else (int(r[3 * b]), 1 if r[3 * b + 1] == 'R' else -1, ord(r[3 * b + 2]) - 65)
      for s, r in enumerate(TNF.split('_')) for b in (0, 1)}
# V at the cuts of the plain run (C simulation from blank tape), by step
PLAIN = {
    161244: '5 1 1 1 3 3 1 1 1 3 3 3 9 5 5 5 5 5 5 5 5 5 3 3 5 5 6',
    8516391: '5 1 1 1 1 1 1 1 1 1 7 3 5 3 5 5 5 5 5 5 5 5 5 5 5 5 5 5 5 5 3 3 5 6',
    12449298: '1 1 1 1 3 3 1 1 1 1 1 1 1 1 3 1 5 5 15 5 5 5 5 5 5 5 5 5 5 5 5 5 5 5 5 3 3 6',
    17682485: '1 1 1 1 1 1 1 1 1 3 1 5 9 1 1 1 1 1 1 1 3 5 5 5 5 5 1 1 23 5 5 5 5 5 5 5 5 5 5 5 5 5 6',
    5745421968: '1 1 1 1 1 1 1 1 1 1 1 1 1 1 5 3 1 7 7 5 15 3 5 5 5 5 5 5 9 5 5 5 1 1 5 17 5 5 5 5 5 5 5 5 5 5 5 5 5 6',
}

plain_block = S.run_block
came = [A]


def run_block(cells, side, st):
    """blocks.run_block with the rule for a head that leaves on the left in B."""
    if side == 'L':
        came[0] = st
    c, ex, q = plain_block(cells, side, st)
    while ex == 'L' and q == B:
        if came[0] not in (B, E):
            return c, ex, C
        came[0] = E
        c, ex, q = plain_block(c, 'L', E)
    return c, ex, q


S.TR.clear()
S.TR.update(TR)
S.TR[C, 0] = (1, -1, A)
S.run_block = run_block


def way_back(left, cells, top, limit=4 * 10 ** 6):
    """Run the head from the right end of the waiting cells in A to the next cut `0 0 V`; V, or None at the limit."""
    t = [0] * 64 + left + cells + top + [0] * 64
    p, s, lo = 63 + len(left) + len(cells), A, 64
    for _ in range(limit):
        if s == A and p < lo and t[p] == t[p + 1] == 0:
            return [len(x) for x in ''.join(map(str, t[p + 2:])).rstrip('0').split('0')]
        lo = min(lo, p)
        w, d, s2 = TR[s, t[p]]
        t[p], p, s = w, p + d, s2
        if p < 2:
            t, p, lo = [0] * 64 + t, p + 64, lo + 64
        if p > len(t) - 2:
            t += [0] * 64
    return None


def next_round(v):
    """(how often the left end sends the head on, the next V)."""
    _, cells, top, m = R.situation(v, ('', 'B'))
    left = [int(x) for x in bin(m)[2:] for _ in (0, 1)] + [0, 1]
    return m, way_back(left, list(cells), list(top))


if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    plain = list(PLAIN.items())
    v = [int(x) for x in plain[0][1].split()]
    for k in range(1, n + 1):
        m, v = next_round(v)
        if v is None:
            print('round %d: the left end sends the head on %d times; the way back does not end in reach' % (k, m))
            break
        known = ''
        if k < len(plain):
            assert ' '.join(map(str, v)) == plain[k][1]
            known = ', as the plain run at step %d' % plain[k][0]
        print('round %d: %d sendings, then V has %d runs, last run %d%s' % (k, m, len(v), v[-1], known))
