"""longrun wrapper for explore7: one round per checkpoint (state = NEST), exit 0 at the fixpoint."""
import os, sys, pickle, collections, time
os.environ.setdefault('ZMAX', '4'); os.environ.setdefault('ETAIL', '1')
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import explore7 as X
from explore2 import key
ck = os.environ.get('LR_CKPT', '/tmp/ck7'); os.makedirs(ck, exist_ok=True)
st = os.path.join(ck, 'state.pkl')
rd = 0
if os.path.exists(st):
    rd, nest = pickle.load(open(st, 'rb')); X.NEST.update(nest)
    print('resumed at round', rd, 'nested', len(X.NEST), flush=True)
while True:
    rd += 1
    nn = {k: v[1] for k, v in X.NEST.items()}
    for _ in range(2):
        for k, (u, after) in X.NEST.items(): X.add_chain2('N%d' % abs(hash(k)), u, after)
    t0 = time.time()
    seen, bad, viol = X.explore(X.STARTS, 10**7)
    msg = 'round %d frames %d nested %d bad %d viol %d (%.0f s)' % (rd, len(seen), len(X.NEST), len(bad), len(viol), time.time() - t0)
    print(msg, flush=True)
    with open(os.path.join(ck, 'round%d.txt' % rd + '.tmp'), 'w') as f:
        f.write(msg + '\n')
        for b in collections.Counter(str(b)[:400] for b in bad).most_common(40): f.write('BAD %s\n' % (b,))
        for v in collections.Counter(str(v)[:400] for v in viol).most_common(40): f.write('VIOL %s\n' % (v,))
        for k, (u, a) in X.NEST.items(): f.write('NEST %s %s\n' % (k, sorted(a)))
        f.write('kinds %s\n' % collections.Counter(k[0][0] for k in seen))
    os.rename(os.path.join(ck, 'round%d.txt' % rd + '.tmp'), os.path.join(ck, 'round%d.txt' % rd))
    pickle.dump((rd, dict(X.NEST)), open(st + '.tmp', 'wb')); os.rename(st + '.tmp', st)
    if {k: v[1] for k, v in X.NEST.items()} == nn: print('FIXPOINT', flush=True); sys.exit(0)
