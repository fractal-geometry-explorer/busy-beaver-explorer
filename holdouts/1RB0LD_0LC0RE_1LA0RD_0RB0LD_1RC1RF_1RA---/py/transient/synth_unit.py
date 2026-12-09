"""Like synth.py, but chains shaped like the run's: whole units d0^a M d1^b X1 d2^c X2 d2^e P (nearest first) and an
oldest unit d0^a M d1^b X1 (blank end) or d0^a (end 1 0) at the far end.  usage: python3 synth_unit.py SEED N"""
import random
import sys

random.seed(int(sys.argv[1]))
ONES = {'d0': '1010', 'M': '0110', 'd1': '0101', 'X1': '1', 'd2': '0101', 'X2': '101', 'P': '1101'}
for _ in range(int(sys.argv[2])):
    r = lambda: random.randint(0, 5)
    toks = []
    for _ in range(random.randint(0, 4)):
        toks += ['d0'] * r() + ['M'] + ['d1'] * r() + ['X1'] + ['d2'] * r() + ['X2'] + ['d2'] * r() + ['P']
    if random.random() < 0.5:
        toks += ['d0'] * r() + ['M'] + ['d1'] * random.randint(1, 8) + ['X1']; end = ''
    else:
        toks += ['d0'] * random.randint(1, 8); end = '10'
    left = end + ''.join(ONES[t] for t in reversed(toks))
    right = '1' + '010' + random.choice(['010', '110', '100', '1010']) * random.randint(1, 4) + '1'
    print('T 0 %d 1 C 0 %s' % (-len(left), left + right))
