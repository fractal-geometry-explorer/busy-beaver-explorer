import sys, subprocess, math
from nestrule import *
tm = sys.argv[1]; maxsteps = float(sys.argv[2]); ncheck = int(sys.argv[3]) if len(sys.argv) > 3 else 6
s = RNest(tm)
targets = [10 ** (math.log10(maxsteps) * (i + 1) / ncheck) for i in range(ncheck)]
bad = 0
for t in targets:
    while s.steps < t and s.halted is None and s.nonhalt is None:
        s.run(s.nmacro + 1)
    if s.steps > 3e9: break
    left, right = s.tape()
    if s.d == -1 and not left: left = [0]
    if s.d == 1 and not right: right = [0]
    out = subprocess.run([__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'at'), tm, str(s.steps)], capture_output=True, text=True).stdout.split('\n')
    q, hp = map(int, out[0].split()); tape = out[1]
    # our head cell index
    hcell = len(left) if s.d == 1 else len(left) - 1
    mine = ''.join(map(str, left + right))
    # strip zeros
    a = 0
    while a < len(mine) - 1 and mine[a] == '0' and a < hcell: a += 1
    b = len(mine)
    while b > a + 1 and mine[b - 1] == '0' and b - 1 > hcell: b -= 1
    ok = (mine[a:b] == tape and hcell - a == hp and q == s.q)
    bad += not ok
    print('steps %d macro %d jumps %d ok %s' % (s.steps, s.nmacro, s.njumps, ok), flush=True)
print('VERIFY', tm, 'BAD' if bad else 'OK')
