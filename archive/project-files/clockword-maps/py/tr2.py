import sys
sys.path.insert(0, "/home/user/busy-beaver-explorer/holdouts/R02-clock-word/py")
import clockx, clock
m = sys.argv[1]; t0 = int(sys.argv[2]); t1 = int(sys.argv[3])
h = clock.Hybrid(m)
h.try_macro = lambda: False
while h.t < t0: h.step()
S = "ABCDEF"
while h.t <= t1:
    lo = h.lo
    row = "".join(("%s" % h.tp[i]) for i in range(lo, h.hi + 1))
    p = h.pos - lo
    print("%7d %s %s" % (h.t, S[h.st], row[:p] + "[" + row[p] + "]" + row[p+1:p+60]))
    if not h.step(): print("HALT"); break
