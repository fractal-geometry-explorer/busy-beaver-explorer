import sys
sys.path.insert(0, "/home/user/busy-beaver-explorer/holdouts/R02-clock-word/py")
import clockx, clock
from vis import tok
def bits(W):
    W = bytes(W)
    ev = W[0::2]; od = W[1::2]
    return "".join(map(str, od)), "".join(map(str, ev))
m = sys.argv[1]; T = int(float(sys.argv[2])); n = int(sys.argv[3])
h = clock.Hybrid(m)
for t, L, W in h.visits(T):
    last = (t, L, W)
c = h.c
t, L, W = last
b, e = bits(W)
print("visit", t, L, b, e)
for i in range(n):
    r = c.P(W)
    if r[0] == "abn":
        print(i, "ABN read", r[1]); break
    pre, rr, cost = r
    W = (pre + W[rr:]).rstrip(b"\0")
    b, e = bits(W)
    print(i, rr, b[:70], e.count("0"))
