"""Like synth_unit.py, but digits random (0 or 1), keeping only chains in which one call at the engine carries off the
far end (digit b passes (b + n) // 2 of n calls on, a multiplier 3 n): the chains an overflow can really meet.
usage: python3 synth_carry.py SEED N"""
import random
import sys

random.seed(int(sys.argv[1]))
ZERO = {'d0': '1000', 'd1': '0100', 'd2': '0001'}
ONE = {'d0': '1010', 'd1': '0101', 'd2': '0101'}
MUL = {'M': '0110', 'X1': '1', 'X2': '101', 'P': '1101'}
made = 0
while made < int(sys.argv[2]):
    r = lambda: random.randint(0, 5)
    toks = []
    for _ in range(random.randint(0, 4)):
        toks += ['d0'] * r() + ['M'] + ['d1'] * r() + ['X1'] + ['d2'] * r() + ['X2'] + ['d2'] * r() + ['P']
    if random.random() < 0.5:
        toks += ['d0'] * r() + ['M'] + ['d1'] * random.randint(1, 8) + ['X1']; end = ''
    else:
        toks += ['d0'] * random.randint(1, 8); end = '10'
    p1 = random.choice([0.5, 0.8, 0.95])
    words = []
    n = 1
    for t in toks:
        if t in MUL:
            words.append(MUL[t]); n *= 3
        else:
            b = 1 if random.random() < p1 else 0
            words.append(ONE[t] if b else ZERO[t]); n = (b + n) // 2
    if n < 1:
        continue
    made += 1
    left = end + ''.join(reversed(words))
    right = '1' + '010' + random.choice(['010', '110', '100', '1010']) * random.randint(1, 4) + '1'
    print('T 0 %d 1 C 0 %s' % (-len(left), left + right))
