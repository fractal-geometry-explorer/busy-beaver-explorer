# Planted configurations of c/plant.c as tapes for c/tmfrom.c (README "Planted scars").
# usage: python3 py/plant_tapes.py dump.txt [macro-step ...] > tapes.txt   (no macro steps: the ones that reached Danger)
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import token_machine as macro

lines = open(sys.argv[1]).read().split('\n')
want = set(sys.argv[2:]) or {l.split()[1] for l in lines if l.startswith('D ')}
for line in lines:
    if not line.startswith('P '):
        continue
    a, b = line[2:].split('|')
    a, b = a.split(), b.split()
    if a[0] not in want:
        continue
    n, T, isD, nL, c, g = map(int, a[:6])
    L = list(map(int, a[6:6 + nL]))
    nR = int(b[0]); v = list(map(int, b[1:]))
    R = [(v[2 * i], None if v[2 * i + 1] < 0 else v[2 * i + 1]) for i in range(nR)]
    cells, h = macro.to_tape(('D' if isD else 'S', L, c, None if g < 0 else g, R))
    print(n, h, ''.join(map(str, cells)))
