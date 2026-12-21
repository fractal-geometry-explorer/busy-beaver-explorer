"""longrun job: lsim.py from blank tape to MAXSTEPS; checks every logged tape of the exact levelsim run (events files
given as arguments) and logs a sample of the tape every 600 s of computation."""
import sys, os, time, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lsim import LSim, fmt, parse
CK = os.environ.get('LR_CKPT', 'ckpt'); os.makedirs(CK, exist_ok=True)
MAX = float(sys.argv[1]); evf = sys.argv[2:]
want = {}
for fn in evf:
    for line in open(fn):
        p = line.split(None, 2)
        if len(p) == 3 and p[0].isdigit() and '...' not in p[2]: want[int(p[0])] = p[2].replace('GEN ', '').strip()
st = os.path.join(CK, 'state.pkl')
if os.path.exists(st):
    X, log = pickle.load(open(st, 'rb'))
    if X.A and not isinstance(X.A[0], list):
        old = X.A; X.A = []; X.sumA = 0; X.kA = 0
        for a in old: X.addA(a, 1)
    if not hasattr(X, 'kA'): X.kA = sum(c for a, c in X.A)
else: X = LSim(); X.start(); log = []
def save():
    tmp = st + '.tmp'; pickle.dump((X, log), open(tmp, 'wb')); os.replace(tmp, st)
    tmp = os.path.join(CK, 'log.txt.tmp'); open(tmp, 'w').write('\n'.join(log) + '\n'); os.replace(tmp, os.path.join(CK, 'log.txt'))
def cb(X):
    if X.rnd in want and X.kA < 10**6:
        f = fmt(parse(X.tape_tokens()))
        log.append('CHECK %d %s' % (X.rnd, 'ok' if f == want[X.rnd] else 'BAD ' + f[:2000]))
while True:
    X.run(MAX, targets=[r for r in want if r > X.rnd], log=cb, wall=600)
    f = X.compact()
    log.append('%d %.6e %s' % (X.rnd, X.steps, f if len(f) < 3000 else f[:1500] + ' ... ' + f[-1400:]))
    save()
    if X.halted: log.append('HALTED'); save(); sys.exit(0)
    if X.steps >= MAX: sys.exit(0)
