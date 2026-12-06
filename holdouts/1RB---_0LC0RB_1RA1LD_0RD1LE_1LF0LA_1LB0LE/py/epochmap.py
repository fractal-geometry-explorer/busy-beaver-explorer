#!/usr/bin/env python3
"""The epoch map of the counter behind the frozen front (6 December 2026).

From round 24 on, the tape at round 4e is (00110)^(e-1) . F0 . X_e, with the 90-cell front
F0 = 0011100 (1100)^8 0110 01 (0110)^11 0 and X_e a word of digits 0110/0010 and doublers 1100.
During an epoch the front touches X only as follows (all other work stays in the front):
  round 4e:   1024, 512, ..., 2, 1 visits at X's first cell (2047 in all), then 2 and 124928 visits at its second cell;
  round 4e+1: 65536, 32768, ..., 2048 visits at its second cell;
and between those calls it reads X's first cell, which is always 0. Hence

    X_(e+1) = V^253954( tail( V^2047(X_e) ) )        (tail drops the first cell)

This script checks the map against the recursive program of py/vx.py for epochs E0..E1 and, with --iface, prints
the interface (every call the front makes into X and every read of X's cells by the front) for one epoch.

usage: epochmap.py [E0 E1] [--iface E]
"""
import sys, os, inspect, textwrap
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vx import VX, M1

F0 = "0011100" + "1100" * 8 + "0110" + "01" + "0110" * 11 + "0"
N0, N1 = 2047, 253954


def counter(x):
    w = x.word()
    while w.startswith('00110'):
        w = w[5:]
    assert w.startswith(F0), w[:100]
    return w[len(F0):]


def epoch_map(X):
    y = VX(M1); y.t = [int(c) for c in X]; y.V(0, N0)
    first = y.t[0]
    y.t = y.t[1:]; y.V(0, N1)
    return first, ''.join(map(str, y.t)).rstrip('0')


def _iface_class():
    """VX whose V logs the front's calls into X (cells >= ys) and its reads of X's cells.

    VX.V moves along the tape inside its own loop (R3/R4 carries), so a hook on the method alone misses moves
    from the front into X; we recompile VX.V's source with a hook at the top of the loop instead."""
    src = textwrap.dedent(inspect.getsource(VX.V))
    hook = ('if i >= self.ys and self.cur < self.ys:\n'
            '    self.log.append(("call", self.rnd, i - self.ys, n)); old = self.cur; self.cur = i\n'
            '    self.V(i, n); self.cur = old; return\n'
            'self.cur = i\n')
    head = '        while n > 0:\n'
    k = src.index(head) + len(head) if head in src else None
    if k is None:
        head = '    while n > 0:\n'; k = src.index(head) + len(head)
    src = src[:k] + textwrap.indent(hook, ' ' * 8) + src[k:]
    ns = dict(vars(sys.modules['vx']))
    exec(src, ns)

    class Iface(VX):
        V = ns['V']
        def __init__(self, m):
            super().__init__(m); self.ys = 10 ** 9; self.log = []; self.rnd = -1; self.cur = -1
        def g(self, i):
            if i >= self.ys and self.cur < self.ys:
                self.log.append(('read', self.rnd, i - self.ys, self.cur - self.ys))
            return self.t[i] if i < len(self.t) else 0
    return Iface


def iface(E):
    x = _iface_class()(M1); x.start()
    while x.round_no < 4 * E:
        x.round()
    w = x.word(); e = 0
    while w.startswith('00110'):
        w = w[5:]; e += 1
    x.ys = 5 * e + len(F0)
    for j in range(4):
        x.rnd = j; x.cur = -1; x.round(); x.ys += 1
    return x.log


if __name__ == '__main__':
    if '--iface' in sys.argv:
        from itertools import groupby
        for k, grp in groupby(iface(int(sys.argv[sys.argv.index('--iface') + 1])), key=lambda t: t[:3]):
            grp = list(grp)
            print('round 4e+%d' % k[1], k[0], 'at X cell', k[2], 'x%d' % len(grp), [t[3] for t in grp][:17])
        sys.exit(0)
    E0, E1 = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (7, 29)
    x = VX(M1); x.start()
    while x.round_no < 4 * E0:
        x.round()
    X = counter(x); ok = True
    for e in range(E0, E1):
        for _ in range(4):
            x.round()
        nxt = counter(x)
        first, pred = epoch_map(X)
        good = first == 0 and pred == nxt.rstrip('0')
        ok &= good
        print(e, '->', e + 1, 'dropped cell', first, 'map agrees' if good else 'MISMATCH', 'counter cells', len(nxt))
        X = nxt
    print('all epochs agree' if ok else 'MISMATCH')
