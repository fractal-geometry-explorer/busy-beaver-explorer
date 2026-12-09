"""py/oacc.py as a resumable long run (the project's longrun checkpoint contract), 9 December 2026.

    python3 py/lr_oacc.py c2|c1 TARGET_LOG10 [--verify]

State in $LR_CKPT/state.txt (oacc's state line: sweeps, steps, digits), plus
  decades.txt   the first state past each power of 10 (digit count, far end, bottom), one line each;
  events.txt    every sweep or jump after which fewer digits have runs >= 10^4 (a digit ran out or two
                merged: the collapses), with the far end before and after;
  RESULT        written when the run ends: TARGET (steps passed 10^TARGET_LOG10), HALT or FAIL with the reason.
All files are replaced whole (atomic rename).  Exits 0 when RESULT is written.
"""
import os
import signal
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
os.environ.setdefault('OJTHR', '3')
import oacc as O  # noqa: E402
import caccel as C  # noqa: E402

which = sys.argv[1]
target = 10 ** int(sys.argv[2])
C.use(which)
CK = os.environ.get('LR_CKPT', '/tmp/lr_oacc_' + which)
os.makedirs(CK, exist_ok=True)
STOP = []
signal.signal(signal.SIGTERM, lambda *a: STOP.append(1))


def put(name, text):
    p = os.path.join(CK, name)
    with open(p + '.tmp', 'w') as f:
        f.write(text)
        f.flush()
        os.fsync(f.fileno())
    os.replace(p + '.tmp', p)


def get(name, default=''):
    p = os.path.join(CK, name)
    return open(p).read() if os.path.exists(p) else default


def brief(st, k=8):
    def f(x):
        s = str(x)
        return s if len(s) <= 14 else '%se%d' % (s[:4], len(s) - 1)
    ctx, d, last, end = st
    top = ' '.join('[%s]%s' % (f(r), w) for w, r in d[:k])
    bot = ' '.join('[%s]%s' % (f(r), w) for w, r in d[-3:])
    return 'n=%d  %s ... %s [%s] %s' % (len(d), top, bot, f(last), end)


sp = os.path.join(CK, 'state.txt')
if os.path.exists(sp):
    n0, T, st = O.load(sp)
else:
    (st, T), n0 = C.start_state(10 ** 6), 0

if '--verify' in sys.argv:
    # the state parses into the digit model and re-serialises to the same line
    line = '%d %d %s\n' % (n0, T, C.DG.show(st))
    assert line.split() == open(sp).read().split() if os.path.exists(sp) else True
    assert C.SPEC.canon_digits(st[1]) == st[1]
    print('verify ok', brief(st))
    sys.exit(0)

decades = get('decades.txt')
events = get('events.txt')
e = O.Engine(st, T, n0)
last_ck = time.time()


def checkpoint(final=None):
    put('decades.txt', decades)
    put('events.txt', events)
    put('state.txt', '%d %d %s\n' % (e.n, e.T, C.DG.show(e.st)))
    put('PROGRESS', 'step %.4e (10^%d) sweeps %.3e digits %d %s\n' % (
        float(e.T) if e.T < 10 ** 300 else 0.0, len(str(e.T)) - 1, float(e.n) if e.n < 10 ** 300 else 0.0,
        len(e.st[1]), {k: (v if v < 10 ** 9 else 'big') for k, v in O.STATS.items()}))
    if final:
        put('RESULT', final)


def nbig(d):
    return sum(1 for w, r in d if r >= 10000)


nextdec = len(str(e.T))     # next power of 10 to log
while True:
    if e.T >= target:
        checkpoint('TARGET passed: step %d (10^%d), %d sweeps\n%s\n' % (e.T, len(str(e.T)) - 1, e.n, brief(e.st, 20)))
        print('DONE target')
        sys.exit(0)
    before = e.st
    try:
        e.step()
    except C.Fail as ex:
        msg = str(ex)
        kind = 'HALT' if 'halt' in msg else 'FAIL'
        checkpoint('%s %s at step %d, %d sweeps\n%s\n' % (kind, msg, e.T, e.n, C.DG.show(before)))
        print(kind, msg)
        sys.exit(0)
    d0, d1 = before[1], e.st[1]
    if nbig(d1) < nbig(d0):
        events += 'step %d sweeps %d\n  before %s\n  after  %s\n' % (e.T, e.n, brief(before), brief(e.st))
    while len(str(e.T)) > nextdec:
        decades += '10^%d step %d  %s\n' % (nextdec, e.T, brief(e.st))
        nextdec += 1
    if time.time() - last_ck > 240:
        checkpoint()
        last_ck = time.time()
    if STOP:
        checkpoint()
        sys.exit(1)
