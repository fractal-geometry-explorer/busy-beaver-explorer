import os, sys
p = os.path.join(os.environ.get('LR_CKPT', '.'), 'state.txt')
if not os.path.exists(p): sys.exit(0)
L = open(p).read().split('\n')
f = L[0].split(); assert f[0] in 'dpt' and len(f) == 11
n = int(L[1]); env = [tuple(map(int, x.split())) for x in L[2:2 + n]]
assert all(len(b) == 2 for b in env)
assert all(g != 1 for g, c in env[:-1]), 'non-canonical environment'
print('ok', f[3])
