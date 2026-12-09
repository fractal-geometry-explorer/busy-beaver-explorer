"""The up-counter shape `1011 ds 1011 U` (U Block-coded: 0110 = 0, 0010 = 1, 1110 = 2, lowest first).
(1) An E-send into `1011 U`: U's lowest digit 0 -> U + 6, back in C; 1 -> halt; 2 -> U + 10 and 1011 -> 1000.
(2) Every arrival of the walking defect at `1011 ds 1011 U` with U = 0 (mod 3) (k = 1..4, all blocks, all U < 3^5
    with U = 0 mod 3, ten zero words behind) runs both trips back in C; the shapes after are counted."""
import itertools
from collections import Counter
TT = "1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC".split('_')
T = {}
for s, x in enumerate('ABCDEF'):
    for b in range(2):
        y = TT[s][3*b:3*b+3]
        T[(x, b)] = None if y[0] == '-' else (int(y[0]), 1 if y[1] == 'R' else -1, y[2])
def W(s): return [int(c) for c in s.replace(' ', '')]
def send(st, t):
    t = list(t); p = 0
    while p >= 0:
        if p >= len(t): t.append(0)
        o = T[(st, t[p])]
        if o is None: return 'HALT', t
        t[p], d, st = o; p += d
    return st, t
BW = ['0110', '0010', '1110']; TW = ['0011', '0001', '0111']
def ws(t): return [''.join(map(str, t[i:i+4])) for i in range(0, len(t), 4)]
print('(1) E-send into 1011 U')
for U in itertools.product(range(3), repeat=2):
    st, t = send('E', W('1011 ' + ' '.join(BW[d] for d in U) + ' 0110' * 4))
    print('  U digits', U, '->', st, ' '.join(ws(t)[:4]))
print('(2) arrivals')
res = Counter()
for k in range(1, 5):
    for ds in itertools.product(range(3), repeat=k):
        for U in range(0, 3 ** 5, 3):
            Ud = [(U // 3 ** i) % 3 for i in range(5)]
            t = W('1011 1000 1011 ' + ' '.join(TW[d] for d in ds) + ' 1011 ' + ' '.join(BW[d] for d in Ud) + ' 0110' * 10)
            sts = []
            for j in range(2):
                st, t = send('F', t); sts.append(st)
                if st != 'C': break
            res[tuple(sts)] += 1
print(' ', dict(res))
