"""Probe a middle collapse of the top region of the c-family counter with a small margin.
Load a state, set the top plain digit's run to TOP and the second to SEC (walls kept), run the exact digit model
(oacc: symbolic sweeps of the machine + closed-form counter jumps) and log the far end at every change.
usage (in this folder): python3 py/cprobe.py py c3 STATE.txt TOP SEC SECONDS MAXCHANGES
(14 December 2026; STATE.txt: a state line of py/lr_oacc.py, e.g. the 10^640 checkpoint of the c3 run)"""
import sys, os, time
os.environ.setdefault('OJTHR', '3')
sys.path.insert(0, sys.argv[1])
import oacc as O, caccel as C
which, path, top, sec, secs, maxch = sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5]), float(sys.argv[6]), int(sys.argv[7])
C.use(which)
n, T, st = O.load(path)
ctx, d, last, end = st
d = list(d)
i = 0
while d[i][0] not in 'ZOT' or d[i][1] == 0:
    i += 1
d[i] = (d[i][0], top); d[i + 1] = (d[i + 1][0], sec)
st = (ctx, d, last, end)
e = O.Engine(st, 0, 0)
def far(s, k=5): return ' '.join('[%s]%s' % (r if r < 10**8 else '%.2e' % r, w) for w, r in s[1][:k])
prev = far(e.st); print('start', prev, flush=True)
t0 = time.time(); ch = 0
try:
    while time.time() - t0 < secs and ch < maxch:
        e.step()
        f = far(e.st)
        if f != prev:
            ch += 1; print(ch, f, flush=True); prev = f
    print('END no halt; sweeps', e.n, 'changes', ch)
except C.Fail as ex:
    print('FAIL/HALT', ex, 'after changes', ch, 'sweeps', e.n, 'steps since start', e.T)
