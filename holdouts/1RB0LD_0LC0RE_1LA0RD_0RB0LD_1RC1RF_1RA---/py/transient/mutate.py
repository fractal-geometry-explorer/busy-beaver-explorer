"""Closure test for the cascade rules: take each cleanly parsed overflow start tape, change the length of every run
of equal digits (to a random length 1..2n+3), keep everything else, and write the mutated tapes as preov lines.
usage: PREOV=preov.txt python3 mutate.py SEED COPIES > mutated.txt   (then harvest.py on it)"""
import random
import sys
from sim import load, s_of
from parse import lparse_tokens
import itertools

random.seed(int(sys.argv[1]))
copies = int(sys.argv[2])
lines = open(__import__('os').environ.get('PREOV', 'preov.txt')).read().split('\n')
for li in range(len(lines)):
    if not lines[li].strip():
        continue
    tape, p, s, lo, hi = load(li)
    if s != 'C':
        continue
    r, toks = lparse_tokens(tape, lo, p - 2, 0)
    if r > 4:
        continue
    x = lines[li].split()
    for _ in range(copies):
        out = []
        for k, g in itertools.groupby(toks):
            n = len(list(g))
            if k.startswith('d'):
                n = random.randint(1, 2 * n + 3)
            out.extend([k.split(':')[1]] * n)
        left = s_of(tape, lo, lo + r - 1) + ''.join(reversed(out))   # far end first
        right = s_of(tape, p - 1, hi)
        cells = left + right
        nlo = p - 1 - len(left)
        print(x[0], x[1], nlo, p, s, x[5], cells)
