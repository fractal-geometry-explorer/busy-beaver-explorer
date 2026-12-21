"""Verify a ghunt checkpoint: replay the first rounds in Python from rounds.txt and check the header is sane."""
import os, sys
ck = os.environ.get('LR_CKPT', '.')
p = os.path.join(ck, 'state.bin')
if not os.path.exists(p): sys.exit(0)
hdr = open(p, 'rb').readline().split()
assert hdr[0] == b'GH1', hdr
rnd = int(hdr[1])
lines = [l.split() for l in open(os.path.join(ck, 'rounds.txt')) if l[0].isdigit()]
assert len(lines) == rnd and all(int(l[0]) == i + 1 for i, l in enumerate(lines)), 'rounds.txt does not match state'
# replay the first min(rnd, 690) rounds with the Python G and compare bit lengths
sys.set_int_max_str_digits(0); sys.setrecursionlimit(100000)
def G(x):
    if x & 1: return (3*x+7) >> 1
    if x == 2: return 10
    z = x+4; a = (z & -z).bit_length()-1; u = z >> a
    assert u not in (1, 5)
    if u == 3: v, k = 10, a-2
    else: v, k = (3*(u-4)+7) >> 1, a-1
    while k >= 0:
        v = (u << (a-k)) - 4 + G(1+v); k -= 1
    return v
n = 5
for i in range(min(rnd, 690)):
    n = G(n); assert n.bit_length() == int(lines[i][1]), ('round', i+1)
print('ok', rnd)
