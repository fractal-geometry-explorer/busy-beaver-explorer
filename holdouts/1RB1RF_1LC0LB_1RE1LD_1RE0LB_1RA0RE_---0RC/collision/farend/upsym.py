"""Arrivals of the walking defect at the up-counter shape `1011 ds 1011 U` for every U = 0 (mod 3) (k = 1..4):
U's digits are read lazily, one more whenever the head would leave the known words in a state other than E, up to
9 digits (the branches still open there are runs of 2s, crossed uniformly by a carry). Prints halts (none), the
number of open branches and the shapes after the two trips: every shape that still has an inner 1011 has U's
lowest digit 0 (the word 0110 after it), so arrivals keep U = 0 (mod 3)."""
import sys, os, itertools
from collections import Counter
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'py'))
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'py', 'far_gadgets.py')).read()
exec(src.split("defs = []")[0])
BWB = ['0110', '0010', '1110']
outs = Counter(); halts = 0; deep = 0
def explore(far, low):
    global halts, deep
    P = '1011' + '1000' + far + ''.join(BWB[d] for d in low)
    r1 = segs(P, 'F', 'C')
    r2 = segs(r1[2], 'F', 'C') if r1[0] == 'ok' else r1
    if r2[0] == 'need':
        if len(low) >= 9: deep += 1; return
        for d in range(3): explore(far, low + [d])
        return
    if r2[0] != 'ok': halts += 1; print('BAD', far, low, r2[:2]); return
    ws = words(r2[2]); i = 0
    while ws[i] == '1001': i += 1
    j = i + 1
    while j < len(ws) and ws[j] in BW: j += 1
    rest = ws[j:]; key = ws[i] + ' t^%d' % (j - i - 1); q = 0
    while q < len(rest) and rest[q] != '1011' and q < 3: key += ' ' + rest[q]; q += 1
    if q < len(rest) and rest[q] == '1011': key += ' 1011 ' + (rest[q + 1] if q + 1 < len(rest) else 'END')
    outs[key] += 1
for k in range(1, 5):
    for ds in itertools.product(range(3), repeat=k):
        explore('1011' + ''.join(BW[d] for d in ds) + '1011', [0])
print('halts', halts, 'open (runs of 2s)', deep)
for k, v in outs.most_common(): print(v, k)
