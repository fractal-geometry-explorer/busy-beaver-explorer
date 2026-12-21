import random, subprocess, sys
sys.path.insert(0, '..'); import emu
MA = '1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF'; MB = '1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF'
def blank(T, n):
    tape = {}; pos = 0; st = 0
    for _ in range(n):
        r = tape.get(pos, 0); w, d, s2 = T[(st, r)]; tape[pos] = w; pos += d; st = s2
    return tape, pos, st
tA, pA, sA = blank(emu.parse(MA), 148); tB, pB, sB = blank(emu.parse(MB), 79)
ka = sorted(k - pA for k, v in tA.items() if v); kb = sorted(k - pB for k, v in tB.items() if v)
assert ka == kb
S = 'ABCDEF'
def go(M, s, tape, h, n):
    p = subprocess.run(['/tmp/runfrom', M, S[s], tape, str(h), str(n)], capture_output=True, text=True)
    return p.stdout.split(), p.stderr.split()
random.seed(int(sys.argv[1])); N = int(sys.argv[2]); steps = sys.argv[3]
agree = dis = halts = 0
for trial in range(N):
    digs = [random.randint(1, int(sys.argv[4])) for _ in range(random.randint(1, 3))]
    cells = set(ka); left = min(ka) - 1
    for d in digs:
        for i in range(d): cells.add(left - 1 - i)
        left -= d + 1
    lo = min(cells) - 2; hi = max(max(cells), 0) + 2
    tape = ''.join('1' if x in cells else '0' for x in range(lo, hi + 1))
    ra, ha = go(MA, sA, tape, -lo, steps); rb, hb = go(MB, sB, tape, -lo, steps)
    com = len(set(ha) & set(hb))
    ok = ra[0] == rb[0]
    agree += ok; dis += not ok; halts += ra[0] == 'halt' or rb[0] == 'halt'
    if not ok or ra[0] == 'halt' or rb[0] == 'halt':
        print(digs, 'G05', ra, 'G07', rb, 'common records', com, len(ha), len(hb), flush=True)
print('agree', agree, 'disagree', dis, 'with a halt', halts)
