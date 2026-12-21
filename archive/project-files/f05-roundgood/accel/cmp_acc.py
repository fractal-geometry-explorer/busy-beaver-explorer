"""compare accelerated and plain Hybrid2 runs: usage cmp_acc.py PYDIR MACHINE N"""
import sys, time, importlib
sys.path.insert(0, sys.argv[1]); sys.path.insert(0, __import__('os').path.dirname(__file__)); sys.setrecursionlimit(10**6)
from decimal import Decimal
import frames, hybrid2, hybrid
M, N = sys.argv[2], int(Decimal(sys.argv[3]))
fr, fa, st = frames.info(M)
def go():
    h = hybrid2.Hybrid2(fa); t = time.time(); r = h.run(ord(st) - 65, N); return h, r, time.time() - t
mode = sys.argv[4] if len(sys.argv) > 4 else 'both'
out = {}
if mode in ('both', 'plain'):
    out['plain'] = go()
import accel; accel.install()
out['acc'] = go()
for k, (h, r, t) in out.items():
    print(k, r, round(t, 1), 'events', len(h.top), 'F', len(h.fev), h.stats)
if 'plain' in out:
    a, b = out['plain'][0], out['acc'][0]
    print('top equal', a.top == b.top, 'fev equal', a.fev == b.fev, 'halted', a.halted, b.halted)
else:
    h = out['acc'][0]
    for e in h.top[-3:]:
        print(len(str(e[0])), e[2][:6], len(e[2]))
