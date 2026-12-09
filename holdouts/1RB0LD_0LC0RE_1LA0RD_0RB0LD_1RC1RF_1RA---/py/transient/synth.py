"""Closure test, synthetic: random all-ones chains of the WF grammar (any number of units and digits), each followed by
the cell 1, the engine at 010 with the head in C on it, a short right counter, and one of the left ends seen in the
run ('', '10', '101' beyond the chain, then blank).  Written as preov lines for harvest.py.
usage: python3 synth.py SEED N > synth.txt"""
import random
import sys

random.seed(int(sys.argv[1]))
N = int(sys.argv[2])
ONES = {'d0': '1010', 'M': '0110', 'd1': '0101', 'X1': '1', 'd2': '0101', 'X2': '101', 'P': '1101'}
for _ in range(N):
    toks = []   # nearest first
    st = 0
    nreg = random.randint(1, 30)
    while len(toks) < nreg:
        if st == 0:
            toks += ['d0'] * random.randint(0, 4) + ['M']; st = 1
        elif st == 1:
            toks += ['d1'] * random.randint(0, 4) + ['X1']; st = 2
        else:
            for _ in range(random.randint(0, 2)):
                toks += ['d2'] * random.randint(0, 4) + ['X2']
            toks += ['d2'] * random.randint(0, 4)
            if random.random() < 0.7:
                toks += ['P']; st = 0
            else:
                break
    # optionally cut the chain inside the last protocol's digits only
    end = random.choice(['', '10', '101'])
    left = end + ''.join(ONES[t] for t in reversed(toks))
    right = '1' + '010' + random.choice(['010', '110', '100', '1010']) * random.randint(1, 4) + '1'
    lo = -len(left)
    cells = left + right
    pos = 1   # cell 0 is the 1, cell 1 the engine's first cell
    print('T 0 %d %d C 0 %s' % (lo, pos, cells))
