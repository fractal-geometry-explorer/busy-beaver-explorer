"""Do the visits of a round grow or shrink on the way through the word?

usage: ROUNDS=./rounds python3 gain.py WORDS SEED               (rounds is built from ../c/rounds.cpp)
       ROUNDS=./rounds python3 gain.py block WORDS LENGTH ...    blocks of random digits that gain less than one factor 108

A piece 011011 (G) doubles plain visits and a digit divides them by 3, so without the entries in state D about
n 2^(number of G) / 3^(number of digits) visits would go past the end of the word.  This prints log2 of the real number
over that one, for random words behind a run of G long enough that the visits do not run out inside the word."""
import collections
import os
import random
import subprocess
import sys
from math import log2

TOKEN = {'G': '011011', 'a': '0111', 'b': '0000', 'c': '0110'}


def visits(ask):
    return subprocess.run([os.environ.get('ROUNDS', './rounds'), 'past'], input='\n'.join(ask) + '\n',
                          capture_output=True, text=True).stdout.split('\n')


def block(words, length):
    random.seed(length)
    ask, plain = [], []
    for _ in range(words):
        w = 'G' * (int(1.6 * length) + 25 + random.randint(0, 40)) + ''.join(random.choice('abc') for _ in range(length)) + 'G' * 6
        kind = random.randint(0, 1)
        ask.append(f'{kind} ' + ''.join(TOKEN[c] for c in w))
        plain.append(log2((8, 16)[kind]) + w.count('G') - length * log2(3))
    gain = [float(o) - p for o, p in zip(visits(ask), plain) if o != 'HALT']
    print(length, 'digits:', sum(g < log2(108) for g in gain), 'of', words, 'gain less than a factor 108; least 2^%.2f' % min(gain), flush=True)


def main(words, seed):
    random.seed(seed)
    ask, plain, group = [], [], []
    for i in range(words):
        length, share = random.choice((24, 48, 96, 192)), random.choice((0, 0.25, 0.5, 0.75))
        w = ''.join('G' if random.random() < share else random.choice('abc') for _ in range(length))
        digits = length - w.count('G')
        w = 'G' * (30 + random.randint(0, 5) + max(0, int(digits * log2(3)) - w.count('G'))) + w
        kind = random.randint(0, 1)
        ask.append(f'{kind} ' + ''.join(TOKEN[c] for c in w))
        plain.append(log2((8, 16)[kind]) + w.count('G') - digits * log2(3))
        group.append((share, length))
    out = visits(ask)
    gain = collections.defaultdict(list)
    for o, p, g in zip(out, plain, group):
        gain[g].append(float('nan') if o == 'HALT' else max(float(o), 0) - p)
    print('share of G  length  words  least  middle  most')
    for g in sorted(gain):
        v = sorted(gain[g])
        print(f'{g[0]:10}  {g[1]:6}  {len(v):5}  {v[0]:5.1f}  {v[len(v) // 2]:6.1f}  {v[-1]:5.1f}')


if __name__ == '__main__':
    if sys.argv[1] == 'block':
        for n in sys.argv[3:]:
            block(int(sys.argv[2]), int(n))
    else:
        main(int(sys.argv[1]), int(sys.argv[2]))
