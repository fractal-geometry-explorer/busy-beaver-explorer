#!/usr/bin/env python3
"""Made-up overflow tapes from which the machine halts, or loses the race of a round (lean/Halting.lean); 27 December 2026.

A tape is written in tokens, farthest first, behind 1.4 (W 2.2, a 2.5, d 4.3, w 2.3, f 3.5, g 2.6, P 3.3, F 3.6), on a used-up old tape.

    python3 halting_tapes.py steps    # the machine itself, step by step, from the tapes of lean/Halting.lean (seconds)
    python3 halting_tapes.py rounds   # round by round: won, lost but readable, or unreadable at the overflow (seconds)
"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from epoch_jump import Old, after_overflow, epoch, used_up
from read_graph import cut
from tape_code import TOK, groups

TABLE = '1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA'
HALTS = {'P W': 801, 'P W5': 921, 'a w f w w f W40 P W3 P W2 P W': 65051, 'a w f w w f w w w W42 P W P P W': 68387,
         'g f f W30 P W P W': 34393, 'g f f w w w w f W56 P W4 P W P W': 115349}
ROUNDS = {'w a W10 d W9 F W10 w F W3': 'won won won lost',
          'F W8 a d W2 P W10 d d W5 P W10 w P W2 P w W2 P w W5 f W2': 'lost won unreadable'}


def toks(s): return ''.join(x[0] * int(x[1:] or 1) for x in s.split())


def halts(T, limit=10 ** 6):
    """Steps until the halt from the frame of lean/Halting.lean (`ovf T`), state B on the first cell of 001."""
    tr = [(w == '1', 1 if d == 'R' else -1, s) for w, d, s in re.findall(r'([01-])([RL-])([A-F-])', TABLE)]
    left = ''.join('11' * q + '10' * p for p, q in [TOK[t] for t in reversed(T)] + [(1, 4)])
    t = {-1 - i: True for i, c in enumerate(left) if c == '1'}; t[2] = True
    x, s = 0, 1
    for n in range(limit):
        w, d, z = tr[2 * s + t.get(x, False)]
        if z == '-':
            return n
        t[x] = w; x += d; s = 'ABCDEF'.index(z)
    return None


def readable(y):
    """`K` of lean/Close.lean: the old tape reads as 10, 0100, 0010, 0101 from its first cell, up to the blank."""
    y = Old(y.pre, list(y.runs)); i = 0
    while not y.blank_from(i):
        t = [y.cell(i + k) for k in range(4)]
        if t[:2] == [1, 0]:
            i += 2
        elif t in ([0, 1, 0, 0], [0, 0, 1, 0], [0, 1, 0, 1]):
            i += 4
        else:
            return False
    return True


def rounds(T, n, keep=40):
    """What each round ends with. After a round that is won only the `keep` runs next to the far end are kept (the
    number of passes of a later round that is won depends on that, but not the outcome: a lost round reads only the far end)."""
    gs, y, out = groups(T), Old([], []), []
    for _ in range(n):
        g, y = after_overflow(gs, y); k, gs, y = epoch(g, y)
        out.append((k, 'won' if used_up(y) else 'lost' if readable(y) else 'unreadable'))
        if used_up(y):
            gs = cut(gs, keep)
        if out[-1][1] == 'unreadable':
            break
    return out


if __name__ == '__main__':
    ok = True
    if sys.argv[1:] == ['steps']:
        for s, n in HALTS.items():
            m = halts(toks(s)); ok &= m == n; print('%-40s %s' % (s, 'halts after %d steps' % m if m is not None else 'no halt found'))
    elif sys.argv[1:] == ['rounds']:
        for s, w in ROUNDS.items():
            r = rounds(toks(s), len(w.split())); ok &= ' '.join(x for _, x in r) == w
            print(s, '\n   ', ', '.join('%s after %s passes' % (x, k if k < 10 ** 9 else '2^%.1f' % __import__('math').log2(k)) for k, x in r))
    else:
        sys.exit(__doc__)
    print('as recorded' if ok else 'NOT as recorded'); sys.exit(not ok)
