"""Random walks in the sea abstraction: look for abstract halts deep down."""
import sys, os, random, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sea import Sea, fmt, END
T, WALKS, DEPTH = map(int, sys.argv[1:4]); rng = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
lens = []; sea = Sea(T); t0 = time.time(); nh = 0; maxl = 0
for wk in range(WALKS):
    t = ((2, END),); path = [t]
    for d in range(DEPTH):
        sea.G(t); sea.solve()
        if sea.halts:
            nh += 1
            w, at = sea.halts[0]
            print('HALT walk', wk, 'depth', d, 'G(', ' '.join(map(fmt, w)), ') at', ' '.join(map(fmt, at)))
            for p in path[-8:]: print('    ', ' '.join(map(fmt, p)))
            sys.stdout.flush()
            sea.halts.clear(); break
        Us = sorted(sea.memo[t], key=str)
        if not Us: break
        U = rng.choice(Us) if rng.random() < 0.5 else max(Us, key=len)
        nx = sorted(sea.split(U, rng.randrange(2)), key=str)
        if not nx: break
        t = rng.choice(nx); path.append(t); maxl = max(maxl, len(t))
    lens.append(len(path))
    if wk % 20 == 0:
        print('   mean walk', sum(lens) / len(lens))
        print('walk', wk, 'halts', nh, 'memo', len(sea.memo), 'maxlen', maxl, '%.0fs' % (time.time() - t0), flush=True)
print('END halts', nh, 'unc', dict(sea.unc))
