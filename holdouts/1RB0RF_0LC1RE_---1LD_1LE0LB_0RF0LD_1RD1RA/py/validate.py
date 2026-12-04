"""Validate leacc.Engine for a machine: (1) the first R rounds from blank tape, extrapolated vs plain (tape and
exact step count); (2) NV random configurations of the shapes met in the orbit, counts 0..6 or 16..90, extrapolated
vs plain.  usage: python3 validate.py MACHINE LQ WORD R ORBIT_ROUNDS NV
"""
import sys, random, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leacc import Engine, first_visit
M, LQ, W, R, RO, NV = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
E = Engine(M, LQ, W, T=16, P=2, maxst=10**10)
c, st = first_visit(E)
for i in range(R):
    r = E.raw(*c); n = E.nxt(c)
    if r[0] != 'ok': print('plain run stops at round', i, r[0], 'steps', st); break
    assert n[0] == 'ok' and r[1] == n[1] and r[2] == n[2], (i, c, r, n)
    st += r[2]; c = r[1]
print('part 1: rounds checked', i, 'steps', st)
E2 = Engine(M, LQ, W, T=16, P=2, maxst=10**8)
c, st = first_visit(E2); shapes = set()
for i in range(RO):
    n = E2.nxt(c)
    if n[0] != 'ok': break
    shapes.add((c[0], c[1], c[2])); c = n[1]
random.seed(1); bad = 0; nt = 0; nh = 0
sh = sorted(shapes)
for k in range(NV):
    off, q, seps = random.choice(sh)
    cnt = tuple(random.choice([random.randint(0, 6), random.randint(16, 90)]) for _ in range(len(seps) - 1))
    r = E2.raw(off, q, seps, cnt)
    try: n = E2.nxt((off, q, seps, cnt))
    except ValueError as e: n = ('err', str(e)[:80])
    if r[0] == 'ok' or n[0] == 'ok':
        nt += 1
        if (r[0], r[1], r[2]) != (n[0], n[1], n[2]): bad += 1; print('BAD', (off, q, seps, cnt), r, n)
    elif r[0] == 'halt' and n[0] in ('halt', 'halt?'): nh += 1
    else: print('other', (off, q, seps, cnt), r[0], n[0])
print('part 2: shapes', len(sh), 'random configs', NV, 'compared', nt, 'both halt', nh, 'mismatches', bad)
