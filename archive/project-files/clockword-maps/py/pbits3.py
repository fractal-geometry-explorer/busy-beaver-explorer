import sys
sys.path.insert(0, "/home/user/busy-beaver-explorer/holdouts/R02-clock-word/py")
import clockx, clock
def bits(W):
    W = bytes(W); return "".join(map(str, W[1::2])), W[0::2].count(0)
m = sys.argv[1]; T = int(float(sys.argv[2])); n = int(sys.argv[3]); thr = int(sys.argv[4])
h = clock.Hybrid(m)
for t, L, W in h.visits(T):
    last = (t, L, W)
c = h.c
t, L, W = last
print("visit", t, L, bits(W))
for i in range(n):
    r = c.P(W)
    if r[0] == "abn":
        print(i, "ABN read", r[1], bits(W)); break
    pre, rr, cost = r
    W = (pre + W[rr:]).rstrip(b"\0")
    if rr >= thr:
        b, z = bits(W)
        print(i, rr, b, z)
