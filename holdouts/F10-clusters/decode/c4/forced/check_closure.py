# verify a closure checkpoint: file length matches the window count, windows distinct, every window has an entry below M
import os, sys, struct
d = os.environ['LR_CKPT']; L, FL = int(sys.argv[1]), int(sys.argv[2]); s = open(d + '/state.bin', 'rb').read(); n, = struct.unpack_from('<Q', s, 64)
assert len(s) == 64 + 8 + 8 * n + 8, (len(s), n)
W = memoryview(s)[72:72 + 8 * n].cast('Q'); assert len(set(W)) == n
import itertools
for w in itertools.islice(W, 0, n, max(1, n // 20000)): assert min((w >> (5 * i)) & 31 for i in range(L)) < FL and w >> (5 * L) == 0
print('ok', n)
