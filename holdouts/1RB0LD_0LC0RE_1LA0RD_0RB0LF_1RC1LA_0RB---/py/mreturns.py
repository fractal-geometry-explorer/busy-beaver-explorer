"""What a carry out of the chain does on 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- (mirrored, renamed, from B as in
`mstagerun.py`): for every event at which the stage law is undefined, the reading there and the next reading in the
layout (at the same event cell: a *return*, or at a new one: a change of stage).

usage: python3 .../py/mreturns.py STAGES [START]
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.argv = [sys.argv[0], 'check'] + sys.argv[1:]
import mstagechange  # noqa: E402  (sets the table and the start)
import stage_law as L  # noqa: E402
from wordchain import ptab  # noqa: E402
from stage_change import phases, val  # noqa: E402


def unit(u):
    return {'sep': '|', 'top': 'T', 'rest': 'R'}.get(u, str(u))


def show(r):
    us, z, its, l = r
    words = ' '.join('[%d:%d %d:%d]' % (len(q), val(q), -1 if p is None else len(p), val(p) if p else 0) for q, p in its + [l])
    return 'left %s | Z %s | %s' % (''.join(unit(u) for u in us), ''.join(map(str, z)), words)


def main(stages):
    tr = ptab(L.M)
    s, cell, events, e0 = mstagechange.start(tr)
    e, stage = None, 0
    while stage < stages:
        ep = e
        e = L.find_event_cell(s, e)
        if e is None:
            print('no event cell'); break
        kind = 'RETURN' if e == ep else 'NEW CELL'
        if e != ep:
            stage += 1
        ev, r = L.next_event(s, e)
        if ev != 'event':
            print(ev); break
        print('  -> %s %d, stage %d: %s' % (kind, e - (ep if ep is not None else e), stage, show(r)))
        while True:
            if L.law(r) is None:
                print('carry out at stage %d, phases %s: %s' % (stage, phases(r[2] + [r[3]]), show(r)))
                break
            j = L.longest(lambda x: L.jump(r, x))
            if j > 1:
                L.write(s, e, L.jump(r, j - 1))
            ev, r = L.next_event(s, e)
            if ev != 'event':
                print(ev); return


if __name__ == '__main__':
    main(int(sys.argv[2]))
