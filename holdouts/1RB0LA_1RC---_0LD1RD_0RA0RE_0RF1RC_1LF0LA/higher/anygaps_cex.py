#!/usr/bin/env python3
"""Mark positions matter: right sides in the walker grammar on which the machine halts (plain simulation, no shortcuts).

From macro step 13,213 on, every restart of the real run is  L0 C> r  with the same left part
L0 = 1^3 0 1^2 0 1^5 0 1^17 0^2 1^3 0 1^3 0 1^2 0 1^3 0 1^3 0 1  and r a list of marks 0^g 1^6, staircase ends
and the remains of the last main counter.  The earlier screens (fuzz2.py, closefuzz.py) suggested that the machine
never halts from L0 C> r whenever the first gap is at least 40.  That is false:

  r = 0^g 1^6 (then blank) halts for g = 3994 and g = 4001 (and for g = 16, 23, the known start-up cases).
  The walker that starts at L0 dies 3978 cells further right, so these are the same two windows again: the machine
  halts when a walker dies with a mark exactly 16 or 23 cells ahead.
  r = 0^a 1^6 0^b 1^6: more halting pairs on lines 4a + b = const, e.g. (3970, 90), (3972, 82), (3990, 10).
  The real restart of macro step 13,213 with its first gap 1257 changed to 3487 halts too.

usage: anygaps_cex.py                 run the built-in cases
       anygaps_cex.py "0^3994 1^6"    run one right side (runs "sym^count", near to far), optional max steps
"""
import sys
TM = '1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA'
L0 = '1^3 0^1 1^2 0^1 1^5 0^1 1^17 0^2 1^3 0^1 1^3 0^1 1^2 0^1 1^3 0^1 1^3 0^1 1^1'
REAL = ('0^1257 1^6 0^2046 1^6 0^510 1^6 0^126 1^6 0^30 1^6 0^6 1^12 0^2 1^4 0^36098 1^7 0^1 1^6 0^1 1^6 0^1 1^6 '
        '0^1 1^6 0^1 1^6 0^1 1^3 0^1 1^3 0^1 1^3 0^2 1^7')   # right side of the restart at macro step 13,213
T = {}
for q, row in enumerate(TM.split('_')):
    for b in range(2):
        x = row[3*b:3*b+3]
        T[(q, b)] = None if x[0] == '-' else (int(x[0]), 1 if x[1] == 'R' else -1, ord(x[2]) - 65)
def cells(runs):
    out = []
    for x in runs.split():
        out += [int(x[0])] * int(x[2:])
    return out
def run(r, maxsteps):
    """State C on the first cell of r, L0 to the left. Returns the number of steps before the halt, or None."""
    left, right = cells(L0), cells(r)
    pad = 10**6
    tape = bytearray(pad + len(left) + len(right) + maxsteps // 100 + pad)
    tape[pad:pad + len(left)] = bytes(left)
    p = pad + len(left)
    tape[p:p + len(right)] = bytes(right)
    s = 2
    for n in range(maxsteps):
        t = T[(s, tape[p])]
        if t is None:
            return n
        tape[p], d, s = t[0], t[1], t[2]
        p += d
    return None
if __name__ == '__main__':
    if len(sys.argv) > 1:
        cases = [(sys.argv[1], sys.argv[1], None)]
        maxsteps = int(float(sys.argv[2])) if len(sys.argv) > 2 else 10**7
    else:
        maxsteps = 10**7
        cases = [('0^3994 1^6', 'first gap 3994', 271808), ('0^4001 1^6', 'first gap 4001', 594435),
                 ('0^3996 1^6', 'first gap 3996', None), ('0^3970 1^6 0^90 1^6', 'gaps 3970, 90', True),
                 (REAL.replace('0^1257 ', '0^3487 ', 1), 'real restart, first gap 3487', 373027),
                 (REAL, 'real restart, unchanged', None)]
    ok = True
    for r, name, want in cases:
        h = run(r, maxsteps)
        print(f'{name}:', f'halts after {h} steps' if h is not None else f'no halt in {maxsteps} steps')
        if want is True:
            ok &= h is not None
        elif len(sys.argv) == 1:
            ok &= h == want
    if len(sys.argv) == 1:
        print('ALL AS EXPECTED' if ok else 'MISMATCH')
        sys.exit(0 if ok else 1)
