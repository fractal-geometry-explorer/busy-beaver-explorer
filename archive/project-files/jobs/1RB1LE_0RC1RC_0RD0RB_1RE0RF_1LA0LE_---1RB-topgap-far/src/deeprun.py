"""Top-gap chain (py/topgap.py) far out: long exact run of 1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB with py/msim.py (big integers), epoch by epoch.
Records every top countdown (step, A) and stops on a halt or when the epoch target is reached."""
import sys, os, time, sys
sys.setrecursionlimit(10000)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import types
_here = os.path.dirname(os.path.abspath(__file__))
if not os.path.isdir(os.path.join(_here, 'bbtools')):
    _p = types.ModuleType('bbtools'); _p.__path__ = [_here]; sys.modules['bbtools'] = _p
import longrun, msim
from bbtools.symtm import Halted
TARGET = int(os.environ.get('EPOCHS', '200'))
st = longrun.load(default=None)
if st is None:
    st = {'sim': msim.Sim(), 'epochs': [], 'halt': None, 'ev': []}
s = st['sim']
orig = msim.match_unit_tail
def spy(li, t1):
    m = orig(li, t1)
    if m and t1 and m[2] == 0:
        if not st['epochs'] or st['epochs'][-1][0] != s.steps:
            st['epochs'].append((s.steps, m[1]))
    return m
msim.match_unit_tail = spy
def log(kind, steps, A, b, n, k):
    if k >= 1 and n > 1000: st['ev'].append((kind, steps, A, b, n, k))
msim.LOG = log
def chain():
    ep = st['epochs']; ev = st['ev']; out = []
    for e in range(len(ep) - 1):
        s0, A = ep[e]; s1, A1 = ep[e + 1]
        rem = 2 * A + 2; ch = []
        for kind, s_, a, b, n, k in ev:
            if kind == 'gap' and s0 < s_ < s1 and 0 <= rem - n < 200:
                ch.append('%d:%d/%d' % (rem - n, a, k)); rem = n - 6 * k
        out.append('%d %d d=%d  %s  | zeros left %d\n' % (A, A1, 3 * A + 2 - A1, ' '.join(ch), rem))
    return ''.join(out)
last = time.time()
def save(final=False):
    e = st['epochs'][-1] if st['epochs'] else (0, 0)
    longrun.atomic_write('epochs.txt', ''.join('%d %d\n' % x for x in st['epochs']).encode())
    longrun.atomic_write('topgap.txt', chain().encode())
    longrun.save(st, progress='epochs %d  last A=%.4e at step %.4e  moves %d  halt=%s' % (len(st['epochs']), e[1], e[0], s.moves, st['halt']))
while len(st['epochs']) < TARGET and st['halt'] is None:
    try:
        msim.run(s, maxmoves=s.moves + 5000)
    except Halted as ex:
        st['halt'] = (s.steps, str(ex)); save(); print('HALT', s.steps, ex); sys.exit(0)
    if time.time() - last > float(os.environ.get("SAVE_S", "240")):
        save(); last = time.time()
save(final=True)
sys.exit(0)
