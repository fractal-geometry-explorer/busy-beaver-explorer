"""How fragile is the run?  Take the token state at random left sweeps (events 1000..300000), change one token,
run on for BUDGET machine steps and count halts.
  A  one closed block a -> a+2 (changes it mod 4, keeps parity)            python3 perturb.py A 100000000 1 40
  B  one zero run z >= 2 -> z+1 (a parity defect)                          python3 perturb.py B 100000000 1 40
  C  a zero run = 0 mod 4 followed by a group of 1s: the group cut to one 1 python3 perturb.py C 100000000 5 200
(results of 9 Dec 2026: A 0/40, B 39/40, C 10/65)"""
import sys, random, copy
from macro import Macro, Halt, INF
kind = sys.argv[1]; budget = int(sys.argv[2])
random.seed(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
nsamp = int(sys.argv[4]) if len(sys.argv) > 4 else 40
base = Macro(); samples = []
targets = sorted(random.sample(range(1000, 300000), nsamp))
ev = 0
while targets:
    base.run_ls(); ev += 1
    if ev == targets[0]:
        samples.append(copy.deepcopy(base)); targets.pop(0)
res = []
for s in samples:
    t0 = s.t
    if kind == 'A':
        if not s.L: continue
        i = random.randrange(len(s.L)); s.L[i] += 2
    elif kind == 'B':
        idx = [i for i in range(len(s.R) - 1) if s.R[i] >= 2]
        if not idx: continue
        i = random.choice(idx); s.R[i] += 1
    else:
        R = s.R[::-1]   # nearest first
        cand = [i for i in range(len(R) - 2) if R[i] < INF and R[i] % 4 == 0 and R[i + 1] == 1]
        if not cand: continue
        i = random.choice(cand); j = i + 1
        while j < len(R) and R[j] == 1: j += 1
        s.R = (R[:i + 1] + R[j:])[::-1]
    try:
        while s.t < t0 + budget: s.run_ls()
        res.append(None)
    except Halt:
        res.append(s.t - t0)
h = sorted(r for r in res if r is not None)
print(kind, 'halted', len(h), 'of', len(res), 'within', budget, 'steps; median halting time', h[len(h) // 2] if h else None)
