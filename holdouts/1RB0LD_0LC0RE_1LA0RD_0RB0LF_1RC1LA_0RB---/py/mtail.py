"""Which changes of stage of 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- are the chain law in front of a tail that
takes the carries out of it.

The event at which a carry leaves R is read as: the first m items (the last of them with its P in the place of R) and
then the rest of the tape as one tail U0.  The chain law of those m items sends some number c of carries into the
tail; if every carry, visited in E and in B, comes back out in A with the same tape (`PS` in lean/MLayers.lean),
U0 -> U1 -> ... -> Uc, the machine reaches the event with the m items changed by the law and the tail Uc
(lean/MReturn.lean, `tail_event`).  For every change of stage of the first ST stages this script looks for the largest
such m, runs the machine from the change to the predicted event and compares every cell.  Where there is none it
tries the whole right side as the tail: one unit into it (`UD`: visits B -> E, F -> C, A -> E, B -> C).

usage: ST=60 python3 holdouts/1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---/py/mtail.py
"""
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.argv = [sys.argv[0], 'check']
import mstagechange  # noqa: E402
import stage_law as L  # noqa: E402
from latestage import copy_sim  # noqa: E402
from wordchain import ptab  # noqa: E402

LIMIT = 2 * 10 ** 5
tr = ptab(L.M)
A, B, C, D, E, F = range(6)


def visit(q, tape, j):
    """One visit in state q of the cells from j on (a dict of changes over the tape): (exit state, changes)."""
    t, base = tape
    t = dict(t)
    p = j
    for _ in range(LIMIT):
        w, d, r = tr[(q, t[p] if p in t else base[p])]
        t[p] = w
        p += d
        q = r
        if p < j:
            return q, t
    return None, t


def same(x, y, base):
    return all((x[i] if i in x else base[i]) == (y[i] if i in y else base[i]) for i in set(x) | set(y))


def carries(items):
    """(items after one unit, number of carries out of the last word)."""
    def k(n):
        return n + 1
    def go(its, n):
        if not its:
            return [], n + 1
        q, p, s = L.qUnit(lambda s: go(*s), its[0][0], its[0][1], (its[1:], n))
        return [(q, p)] + s[0], s[1]
    return go(items, 0)


def tails(s, e, r):
    """The largest m (and its data) for which the tail after m items takes its carries; None if there is none."""
    us, z, its, l = r
    if l[1] is None:
        chain = its
    else:
        chain = its + [l]
    j = e + 1 + 4 * len(z)
    ends = []
    for q, p in chain:
        j += 4 + 4 * len(q) + 4 * len(p)
        ends.append(j)
        j += 2
    why = []
    for m in range(len(chain), 0, -1):
        new, c = carries(chain[:m])
        t = {}
        ok = True
        for i in range(c):
            (r1, t1), (r2, t2) = visit(E, (t, s.t), ends[m - 1]), visit(B, (t, s.t), ends[m - 1])
            if r1 != A or r2 != A or not same(t1, t2, s.t):
                why.append((m - len(chain), 'carry %d of %d' % (i + 1, c), r1, r2))
                ok = False
                break
            t = t1
        if ok:
            return m, len(chain), c, new, t, ends[m - 1]
    return None, len(chain), why


def unit(s, j):
    """The four visits of a unit (B -> E, F -> C, A -> E, B -> C, `UD` in lean/MLayers.lean) made on the whole right
    side, the cells from j on: the changes, or None if some visit comes out in another state."""
    t = {}
    for q, r in ((B, E), (F, C), (A, E), (B, C)):
        x, t = visit(q, (t, s.t), j)
        if x != r:
            return None
    return t


def agrees_unit(s, e, us, t):
    """Whether the next event at cell e has exactly the cells t on the right and one increment on the left, and reads
    in the layout."""
    want = copy_sim(s)
    for i, v in t.items():
        want.t[i] = v
    for i in range(1, 7):
        c = copy_sim(s) if i == 1 else c
        ev, _ = L.run_to_event(c, e, 10 ** 6)
        if ev != 'event':
            return False
        r = L.read(c, e)
        if r is not None and r[0] == us and all(want.t[p] == c.t[p] for p in range(e + 1, max(t) + 400)):
            return True
    return False


def agrees(s, e, us, x):
    """Whether one of the next events at cell e (up to 6) has exactly the predicted cells; its number, or None."""
    m, n, k, new, t, end = x
    want = copy_sim(s)
    for i, v in t.items():
        want.t[i] = v
    L.write(want, e, (us, [], new[:-1], new[-1]))
    c = copy_sim(s)
    for i in range(1, 7):
        ev, _ = L.run_to_event(c, e, 10 ** 6)
        if ev != 'event':
            return None
        if all(want.t[p] == c.t[p] for p in range(s.t.find(1) - 40, max(max(t, default=0), end) + 400)):
            return i
    return None


def main():
    s, cell, _, _ = mstagechange.start(tr)
    e = None
    stats = collections.Counter()
    stage = 0
    key = None
    while True:
        ep = e
        e = L.find_event_cell(s, e)
        if key is not None:
            stats[('back to the cell' if e == ep else 'new cell',) + key] += 1
        if e is None:
            break
        if e != ep:
            stage += 1
            if stage > int(os.environ.get('ST', '40')):
                break
        ev, r = L.next_event(s, e)
        if ev != 'event':
            break
        while L.law(r) is not None:
            j = L.longest(lambda x: L.jump(r, x))
            if j > 1:
                L.write(s, e, L.jump(r, j - 1))
            ev, r = L.next_event(s, e)
            if ev != 'event':
                return
        us = L.linc(r[0])
        x = tails(s, e, r) if L.evNext(*r[1:]) is None else None
        if x is None:
            key = ('no carry out of R', 'left carry' if us is None else '')
        elif x[0] is None:
            u = unit(s, e + 1) if us is not None and not r[1] else None
            key = ('no tail', 'a unit into the whole right side, ' + ('cells agree' if agrees_unit(s, e, us, u) else
                                                                      'cells differ') if u else 'no unit', 'open last item' if r[3][1] is None else '', str(x[2][-1][1:]))
        else:
            n = agrees(s, e, us, x) if us is not None and not r[1] else None
            key = ('tail', '%d items in it' % (x[1] - x[0]), '%d carries' % x[2], 'Z not empty' if r[1] else '',
                   'left carry' if us is None else '', 'cells agree' if n else 'cells differ')
        if os.environ.get('SHOW') and (x is None or x[0] is None or 'cells differ' in key):
            print('stage', stage, r, x if x is None or x[0] is None else (x[:4], n))
    for k, v in sorted(stats.items(), key=lambda kv: -kv[1]):
        print(v, *[i for i in k if i])


if __name__ == '__main__':
    main()
