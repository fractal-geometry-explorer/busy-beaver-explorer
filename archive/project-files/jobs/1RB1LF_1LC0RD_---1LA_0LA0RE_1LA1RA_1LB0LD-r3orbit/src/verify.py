# checks the checkpoint: header parses, the round count is a multiple of the segment or KT, and the state has at most
# the bits of 3^(KT - done)
import os, sys, math
d = os.environ.get("LR_CKPT", ".")
p = os.path.join(d, "state.bin")
if not os.path.exists(p): sys.exit(0)
KT = 1 << 32
with open(p, "rb") as f:
    T, done, _ = f.readline().split(); done = int(done)
    size = int.from_bytes(f.read(4), "big", signed=True)
assert 0 <= done <= KT and done % (1 << 28) == 0 or done == KT, done
assert abs(size) * 8 <= (KT - done) * math.log2(3) + 64, (size, done)
print("ok", T, done, abs(size))
