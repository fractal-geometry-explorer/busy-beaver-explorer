"""Arrivals far more often than the real schedule allows: from random up-counter shapes `1011 ds 1011 U` (k = 1..4,
U = 0 mod 3 with 7 digits), 12 arrivals of the walking defect, each after 0..40 trips. Exact sends (the tape is
extended with blank cells as needed). Prints how each run ends: 'ok', a trip that comes back in B ('tripB', absorbed
by the row word in front, `TripB.row`), or a halt during an arrival ('arrHALT', the `tarr<i>` trap: an arrival
within a few trips of one that left a `0000` top word). Usage: python3 quick_arrivals.py SEED RUNS [show]."""
import random, sys
from collections import Counter
TT = "1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC".split('_')
T = {}
for s, x in enumerate('ABCDEF'):
    for b in range(2):
        y = TT[s][3*b:3*b+3]
        T[(x, b)] = None if y[0] == '-' else (int(y[0]), 1 if y[1] == 'R' else -1, y[2])
UB = ['0110', '0010', '1110']; BW = ['0011', '0001', '0111']
def send(st, t):
    t = list(t); p = 0
    while p >= 0:
        if p >= len(t): t.append(0)
        o = T[(st, t[p])]
        if o is None: return 'HALT', t
        t[p], d, st = o; p += d
    return st, t
def wsx(t, n=14): w = ''.join(map(str, t[:4*n])); return ' '.join(w[i:i+4] for i in range(0, len(w), 4))
random.seed(int(sys.argv[1])); show = len(sys.argv) > 3
c = Counter()
for run in range(int(sys.argv[2])):
    k = random.randint(1, 4); ds = [random.randrange(3) for _ in range(k)]
    v = random.randrange(0, 3 ** 6) * 3
    far = [int(x) for x in ('1011' + ''.join(BW[d] for d in ds) + '1011' + ''.join(UB[(v // 3**i) % 3] for i in range(7)) + '0110' * 3)]
    hist = ['start ' + wsx(far)]; bad = None
    for arr in range(12):
        ms = random.randint(0, 40)
        for m in range(ms):
            st, far = send('F', far)
            if st != 'C': bad = 'trip' + st; hist.append('trip %d -> %s: %s' % (m, st, wsx(far))); break
        if bad: break
        tape = [1, 0, 1, 1, 1, 0, 0, 0] + far
        for j in range(2):
            st, tape = send('F', tape)
            if st != 'C': bad = 'arr' + st; hist.append('arrival trip %d -> %s: %s' % (j, st, wsx(tape, 16))); break
        if bad: break
        far = tape[8:]; hist.append('%d trips, arrival -> %s' % (ms, wsx(far)))
    c[bad or 'ok'] += 1
    if bad and show: print('\n'.join(hist) + '\n')
print(dict(c))
