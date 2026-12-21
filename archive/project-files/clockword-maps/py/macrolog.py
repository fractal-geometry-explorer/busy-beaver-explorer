import sys
sys.path.insert(0, "/home/user/busy-beaver-explorer/holdouts/R02-clock-word/py")
import clockx, clock
m = sys.argv[1]; t0 = float(sys.argv[2]); t1 = float(sys.argv[3])
h = clock.Hybrid(m)
orig = h.try_macro
log = []
def tm():
    t = h.t; p = h.pos
    ok = orig()
    if ok and t >= t0:
        log.append((t, h.t - t, p - h.lo))
    return ok
h.try_macro = tm
for t, L, W in h.visits(int(t1)):
    if t == "HALT": break
    if t >= t0:
        print("visit", t, L, len(W), "macros since:", [(a, b, c) for a, b, c in log][:12], len(log))
        log.clear()
