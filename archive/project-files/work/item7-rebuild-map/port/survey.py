"""Survey the clean visits of a rebuild of 163594: state E at a header with two zeros left; parse the cells between
the untouched rest and the gap as digit words + a short suffix."""
import sys, random, collections
sys.path.insert(0, '/home/user/bbe/holdouts/1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB/py')
from rebuild import Rebuilder
M = "1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---"
rb = Rebuilder(M)
ST = "ABCDEF".index(rb.S)
HD = ("0110101", "0110111")

def cells(c, a, b):
    return "".join(str(c.get(i)) for i in range(a, b))

def trace(N, n):
    left = rb.encode(N, "1")
    tape = left + "00" + HD[0] + "11" * n + "1"
    c = rb.setup(tape, len(left) + 2)
    base = 1  # cell after the sentinel
    visits = []
    steps = 0
    tab = c.tab
    while steps < 10 ** 7:
        mt = c.match()
        if mt and mt[0] == 'tick':
            _, lc, key, VV, nb = mt
            f = rb.classify(c, lc, key, nb)
            if f is not None and steps > 0:
                visits.append(('END', key[1]))
                return visits
            w, u = lc[0], lc[1]
            k = min((1 << w) - 1 - u, VV)
            if k > 0:
                visits.append(('phase', w, u, k))
                c.jump(lc, key, VV, nb); steps += 1
                continue
        i = c.pos + c.off
        if i < 1 or i >= len(c.c) - 1:
            c.grow(); i = c.pos + c.off
        tr = tab[2 * c.state + c.c[i]]
        if tr is None:
            visits.append(('HALT',)); return visits
        c.c[i] = tr[0]; c.pos += tr[1]; c.state = tr[2]; steps += 1
        c.lo = min(c.lo, c.pos); c.hi = max(c.hi, c.pos)
        if c.state == ST:
            H = cells(c, c.pos, c.pos + 7)
            if H in HD and not c.get(c.pos - 1) and not c.get(c.pos - 2):
                body = cells(c, 1 + c.lo if False else 0, c.pos - 2)
                body = cells(c, c.lo, c.pos - 2).lstrip('0')
                visits.append(('clean', H, body, len(body)))
    return visits

