# plausibility check of a checkpoint: n = 2x + y grows 1 to 4 per rule (about 2.3 on average), counts are sane
import os, sys
p = os.path.join(os.environ.get("LR_CKPT", "."), "state.txt")
if not os.path.exists(p): sys.exit(0)
v = open(p).read().split()
assert len(v) == 37, len(v)
x, y, r = int(v[0]), int(v[1]), int(v[2]); c = [int(t) for t in v[4:]]
n = 2 * x + y
assert r >= 20000000000000 and 1.8 * r < n < 3.0 * r, (x, y, r)
assert c[16] == 0 or os.path.exists(os.path.join(os.path.dirname(p), "HALT.txt"))
assert all(t >= 0 for t in c) and sum(c) >= 60
print("ok", r)
