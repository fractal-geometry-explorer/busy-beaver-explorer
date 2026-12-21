import os, pickle, sys
from gmpy2 import from_binary
p = os.path.join(os.environ.get('LR_CKPT', '.'), 'state.pkl')
if not os.path.exists(p): sys.exit(0)
st = pickle.load(open(p, 'rb')); n = from_binary(st['n'])
assert st['f'] in ('1', 'X', 'Y', 'Z') and st['k'] >= 0 and n >= 0 and st['i'] >= 0
print('ok', st['i'])
