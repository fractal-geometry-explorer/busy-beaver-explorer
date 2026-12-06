"""Controls for absfix.py: the toy maps of controls.py, both directions, three abstractions.
Expected: the three non-halting toys that a residue argument proves close for some (T, M); the halting toys never close."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from absfix import screen
from controls import CONTROLS
WANT_CLOSED = {'toy-parity', 'toy-mod3-shield', 'toy-needs-widening'}   # toy-diagonal needs an exact difference
bad = 0
for C in CONTROLS:
    res = {(T, M, d): screen(C, lambda mo, i: (T, M), tlimit=20, direction=d)['res'] for T, M in [(2, 2), (2, 3), (4, 6)] for d in ('fwd', 'bwd')}
    closed = [k for k, v in res.items() if v == 'CLOSED']
    for (T, M, _), v in res.items():
        if res[(T, M, 'fwd')] != res[(T, M, 'bwd')]: bad += 1; print('  direction mismatch', C['name'], T, M)
    if C['expect'] == 'halt' and closed: bad += 1
    if C['name'] in WANT_CLOSED and not closed: bad += 1
    print(C['name'], C['expect'], 'closed with', sorted({(T, M) for T, M, _ in closed}) or 'nothing')
print('FAIL' if bad else 'OK')
sys.exit(1 if bad else 0)
