# Do 1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF (G05) and 1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF (G07)
# halt together? Start both from the same tape with random digit blocks on the left, in the states they have
# at a shared record event, and compare outcomes.
import random, sys
sys.path.insert(0, '..')
import emu
MA = '1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF'
MB = '1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF'
TA, TB = emu.parse(MA), emu.parse(MB)
def run(T, tape, pos, st, maxs):
    tape = dict(tape); recs = []; lo = min(tape); hi = max(tape)
    for t in range(maxs):
        r = tape.get(pos, 0); tr = T[(st, r)]
        if tr is None: return ('halt', t, recs)
        tape[pos] = tr[0]; pos += tr[1]; st = tr[2]
        if pos > hi:
            hi = pos
            cells = sorted(k for k, v in tape.items() if v)
            recs.append(hash((tuple(cells), pos)))
        if pos < lo:
            lo = pos
    return ('run', maxs, recs)
def blank(T, n):
    tape = {}; pos = 0; st = 0
    for _ in range(n):
        r = tape.get(pos, 0); w, d, s2 = T[(st, r)]; tape[pos] = w; pos += d; st = s2
    return tape, pos, st
# shared event: A at step 148, B at step 79 (both in a record on the right)
tA, pA, sA = blank(TA, 148); tB, pB, sB = blank(TB, 79)
ka = sorted(k - pA for k, v in tA.items() if v); kb = sorted(k - pB for k, v in tB.items() if v)
assert ka == kb, (ka, kb)
print('shared tape (relative to head):', ka, 'states', 'ABCDEF'[sA], 'ABCDEF'[sB])
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
same = diff = 0
for trial in range(int(sys.argv[2]) if len(sys.argv) > 2 else 200):
    base = {k: 1 for k in ka}
    left = min(ka) - 1
    # prepend random digits 1^d 0 to the left
    for _ in range(random.randint(1, 4)):
        d = random.randint(1, 40)
        for i in range(d): base[left - 1 - i] = 1
        left -= d + 1
    ra = run(TA, base, 0, sA, 2_000_000); rb = run(TB, base, 0, sB, 2_000_000)
    common = len(set(ra[2]) & set(rb[2]))
    agree = (ra[0] == rb[0])
    same += agree; diff += not agree
    if not agree or ra[0] == 'halt':
        print(trial, ra[0], ra[1], rb[0], rb[1], 'common right records', common, 'of', len(ra[2]), len(rb[2]))
print('agree', same, 'disagree', diff)
