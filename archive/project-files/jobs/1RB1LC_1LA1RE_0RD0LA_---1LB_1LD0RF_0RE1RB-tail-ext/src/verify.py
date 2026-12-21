import os, pickle, sys
p = os.path.join(os.environ.get('LR_CKPT', '.'), 'state.pkl')
if not os.path.exists(p): sys.exit(0)
st = pickle.load(open(p, 'rb'))
ev = st['events']
assert all(a[0] < b[0] for a, b in zip(ev, ev[1:]))
assert all(set(W) <= set('01') for _, _, W in ev)
print('ok', len(ev))
