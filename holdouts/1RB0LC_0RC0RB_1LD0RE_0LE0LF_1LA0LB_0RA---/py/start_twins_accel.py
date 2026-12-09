"""compare the block lists of a start twin pair (start A list + 16 in the first block = start C list), accelerated
usage: start_twins_accel.py MACHINE_A MACHINE_C STEPS"""
import sys, time
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__))); sys.setrecursionlimit(10**6)
from decimal import Decimal
import frames, hybrid2, accel
accel.install()
N = int(Decimal(sys.argv[3]))
def run(m):
    fr, fa, st = frames.info(m); h = hybrid2.Hybrid2(fa); t = time.time(); r = h.run(ord(st) - 65, N); return h, r, time.time() - t
ha, ra, ta = run(sys.argv[1]); hc, rc, tc = run(sys.argv[2])
A = [x[2] for x in ha.top]; C = [x[2] for x in hc.top]
print("events", len(A), len(C), "halt", ha.halted, hc.halted, "secs", round(ta), round(tc), "F", len(ha.fev), len(hc.fev), "jumps", ha.stats.get("jumps"), hc.stats.get("jumps"))
off = None
for j in range(len(C)):
    for i in range(len(A)):
        if len(A[i]) > 1 and C[j][0] == A[i][0] + 16 and C[j][1:] == A[i][1:]:
            off = j - i; break
    if off is not None: break
i0 = i
print("offset", off, "first aligned A event", i0)
agree = 0; part = None
for i in range(i0, len(A)):
    j = i + off
    if 0 <= j < len(C):
        if C[j][0] == A[i][0] + 16 and C[j][1:] == A[i][1:]:
            agree += 1
        else:
            part = i; break
fb = [l[0] for l in A[15:]]
print("agree", agree, "PART at A event %s" % part if part is not None else "no parting",
      "min first block from event 15", min(fb) if fb else None, "last step digits", len(str(ha.top[-1][0])))
runs = [(i, A[i][0], A[i][1], A[i + 1][0]) for i in range(15, len(A) - 1) if A[i + 1][0] != A[i][0]]
print("first-block changes (event, b1, b2, new b1):", runs[:20])
