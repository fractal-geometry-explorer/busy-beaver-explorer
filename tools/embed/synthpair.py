# usage: synthpair.py MA tA MB tB seed N steps maxdig [mirror]
# Both machines are run to the given steps (a shared configuration up to shift); then random blocks 1^d 0 are added
# left of the tape and both are run from the same perturbed tape. Prints agreement of halting.
import os, random, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import emu
MA, tA, MB, tB = sys.argv[1], int(sys.argv[2]), sys.argv[3], int(sys.argv[4])
seed, N, steps, maxdig = int(sys.argv[5]), int(sys.argv[6]), sys.argv[7], int(sys.argv[8])
side = sys.argv[9] if len(sys.argv) > 9 else 'L'
def blank(T, n):
    tape = {}; pos = 0; st = 0
    for _ in range(n):
        r = tape.get(pos, 0); w, d, s2 = T[(st, r)]; tape[pos] = w; pos += d; st = s2
    return tape, pos, st
a, pA, sA = blank(emu.parse(MA), tA); b, pB, sB = blank(emu.parse(MB), tB)
ka = sorted(k - pA for k, v in a.items() if v); kb = sorted(k - pB for k, v in b.items() if v)
assert ka == kb, 'not a shared configuration'
S = 'ABCDEF'
def go(M, s, tape, h, n):
    p = subprocess.run([os.environ.get('RUNFROM', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'runfrom')), M, S[s], tape, str(h), str(n)], capture_output=True, text=True)
    return p.stdout.split(), set(p.stderr.split())
random.seed(seed); agree = dis = halts = 0
for trial in range(N):
    digs = [random.randint(1, maxdig) for _ in range(random.randint(1, 3))]
    cells = set(ka)
    if side == 'L':
        e = min(ka) - 1
        for d in digs:
            for i in range(d): cells.add(e - 1 - i)
            e -= d + 1
    else:
        e = max(ka) + 1
        for d in digs:
            for i in range(d): cells.add(e + 1 + i)
            e += d + 1
    lo = min(min(cells), 0) - 2; hi = max(max(cells), 0) + 2
    tape = ''.join('1' if x in cells else '0' for x in range(lo, hi + 1))
    ra, ha = go(MA, sA, tape, -lo, steps); rb, hb = go(MB, sB, tape, -lo, steps)
    ok = ra[0] == rb[0]; agree += ok; dis += not ok; halts += 'halt' in (ra[0], rb[0])
    if not ok:
        print(digs, 'A', ra, 'B', rb, 'common right records', len(ha & hb), len(ha), len(hb), flush=True)
print('agree', agree, 'disagree', dis, 'trials with a halt', halts)
