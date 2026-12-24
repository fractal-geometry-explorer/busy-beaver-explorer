"""Which rule of lean/MCell.lean or lean/MSweep.lean applies at the changes of stage of
1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---.

c/mcell.cpp classifies every event of the first 5*10^9 steps.  This script does the same at the changes of stage of
the stage follower, which jumps over the events in between and so gets much further.  It counts the
changes by the rule that applies, or by the shape of the right side and the left end where none does.

usage: ST=60 python3 holdouts/1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---/py/mcell_stages.py
"""
import collections
import os

import mtail as T
from mtail import L, D, E, F

# the 29 cells of `stageEnd` in lean/MCell.lean, in tape order
STAGE_END = '00101011010101010101010101010'

# `words` and `startWords` of lean/MSweep.lean, read away from the event cell
WORDS = ('110110010111', '00100010111', '00100100111', '10100010111', '0001000100', '1011001000', '1100100111', '001110101', '101110101', '1100111', '000001', '111000', '111011', '1111')
START_WORDS = ('0010011100', '0011100')


def left_ok(t, j):
    """`LeftOK`: the visit in D of the tape from cell j (a 0) leftwards ends in E or F."""
    c, p, q = {}, j, D
    for _ in range(10 ** 6):
        w, d, r = T.tr[(q, c[p] if p in c else t[p])]
        c[p] = w
        p += d
        q = r
        if p > j:
            return q in (E, F)
    return False


def word(t, j, k):
    return ''.join(str(t[i]) for i in range(j, j + k))


def clean(t, j, start=False):
    """`Clean` (and `CleanStart`) of lean/MSweep.lean for the left tape from cell j leftwards."""
    left = ''.join(str(t[j - i]) for i in range(j - t.find(1) + 20))
    return not any(w in left for w in WORDS) and not (start and left.startswith(START_WORDS))


def z_end(t, j):
    while word(t, j, 4) in ('0010', '1010'):
        j += 4
    return j


def layout(t, j):
    j = z_end(t, j)
    if word(t, j, 2) != '11':
        return False
    j += 2
    while word(t, j, 4) == '0001':
        j += 4
    return word(t, j, 2) == '01'


def rule(s, e):
    t, j = s.t, e + 1
    if z_end(t, j) > j:
        return 'z1' if t[j] else 'z0' if left_ok(t, e - 1) else 'open: z0'
    if t[j + 2] == 0 and layout(t, j + 3):
        return 'q110'
    q = []
    i = j + 2
    while word(t, i, 4) in ('0001', '0101'):
        q.append(t[i + 1])
        i += 4
    if word(t, i, 4) == '0100':
        if all(q):
            return 'q1' if word(t, e - 3, 2) == '01' and left_ok(t, e - 3) else 'open: Q = 1^w, left end ' + word(t, e - 12, 12)
        if q[0] == 0 and all(q[1:]):
            return 'q2' if word(t, e - 29, 29) == STAGE_END else 'open: Q = 0 1^k, left end ' + word(t, e - 30, 30)
        if q[:2] == [1, 0] and all(q[2:]):
            i += 3
            old, t[i] = t[i], 1
            good = layout(t, i)
            t[i] = old
            return 'q3' if good else 'open: Q = 1 0 1^k'
    if T.unit(s, j) is not None and left_ok(t, e - 1):
        return 'unit'
    return 'open: another shape'


def main():
    s, cell, _, _ = T.mstagechange.start(T.tr)
    stats = collections.Counter()
    e, stage, key = None, 0, None
    while True:
        ep, e = e, L.find_event_cell(s, e)
        if key is not None:
            stats['back to the cell' if e == ep else 'new cell', key] += 1
        if e is None:
            break
        stage += e != ep
        if stage > int(os.environ.get('ST', '40')):
            break
        ev, r = L.next_event(s, e)
        while ev == 'event' and L.law(r) is not None:
            j = L.longest(lambda x: L.jump(r, x))
            if j > 1:
                L.write(s, e, L.jump(r, j - 1))
            ev, r = L.next_event(s, e)
        if ev != 'event':
            break
        key = rule(s, e)
        if key.startswith('open: Q = ') and ' left end ' in key and clean(s.t, e - 1, '0 1^k' in key):
            key = 'clean left tape (lean/MSweep.lean), ' + key[6:]
    for (a, b), v in sorted(stats.items(), key=lambda kv: -kv[1]):
        print('%4d  %-17s %s' % (v, a, b))


if __name__ == '__main__':
    main()
