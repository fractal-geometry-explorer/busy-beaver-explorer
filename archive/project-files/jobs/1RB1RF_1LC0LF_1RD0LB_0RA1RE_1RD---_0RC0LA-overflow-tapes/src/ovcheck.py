import os, struct, sys
d = os.environ.get('LR_CKPT', '.')
p = os.path.join(d, 'state.bin')
if not os.path.exists(p): sys.exit(0)
b = open(p, 'rb').read()
magic, k, st, head, lo, hi, last = struct.unpack('<7q', b[:56])
assert magic == 0x4f5652554e31 and lo <= head <= hi and len(b) == 56 + hi - lo + 1 and set(b[56:]) <= {0, 1}, 'bad'
print('ok', k)
