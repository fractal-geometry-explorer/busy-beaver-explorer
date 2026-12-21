"""accelerated Hybrid2 vs plain hybrid.Hybrid on a machine: usage val.py PYDIR MACHINE N"""
import sys, time
sys.path.insert(0, sys.argv[1]); sys.path.insert(0, __import__('os').path.dirname(__file__)); sys.setrecursionlimit(10**6)
from decimal import Decimal
import frames, hybrid, hybrid2, f05_run
M, N = sys.argv[2], int(Decimal(sys.argv[3]))
fr, fa, st = frames.info(M)
t = time.time(); a = (hybrid2.Hybrid2 if f05_run.needs_raw(fa) else hybrid.Hybrid)(fa); a.run(ord(st) - 65, N); ta = time.time() - t
import accel; accel.install()
t = time.time(); b = hybrid2.Hybrid2(fa); b.run(ord(st) - 65, N); tb = time.time() - t
print(M, 'plain', round(ta, 1), 'acc', round(tb, 1), 'events', len(a.top), len(b.top), 'top equal', a.top == b.top, 'fev equal', a.fev == b.fev, 'jumps', b.stats.get('jumps'), flush=True)
