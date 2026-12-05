"""Shape screen of 1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB: tapes of the counter shape with short blocks halt.

This machine runs the same tape as its twin 1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD (state D here is D there;
Lean: the twin's lean/Twin.lean).  At the left end the run shows the counter tapes

    D> 0 b (ba)^n1 s1 (ba)^n2 s2 ... (ba)^nk sk 1^4        a = 10, b = 1110, s in {a, b, ab, bb} (digits 0..3)

The screen runs this machine, and the twin, from N random such tapes (1 to 3 inner separators, blocks 1..6) and
from the two tapes proved to halt in lean/Perturbed.lean, and prints how many halt within STEPS steps.

usage: gcc -O2 -o /tmp/batchrun tools/c/batchrun.c
       python3 holdouts/1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB/py/shape_screen.py [N] [STEPS] [SEED]
"""
import random
import subprocess
import sys
from collections import Counter

M = '1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB'
TWIN = '1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD'
BATCH = '/tmp/batchrun'
A, B = '10', '1110'
SEP = {0: A, 1: B, 2: A + B, 3: B + B}


def counter(n1, ds, last):
    return '0' + B + (B + A) * n1 + ''.join(SEP[d] + (B + A) * n for d, n in ds) + SEP[last] + '1111'


def run(machine, tapes, steps):
    inp = ''.join('%s 0\n' % t for t in tapes)
    out = subprocess.run([BATCH, machine, 'D', str(steps)], input=inp, capture_output=True, text=True,
                         check=True).stdout.split('\n')
    return [tuple(x.split()) for x in out[:len(tapes)]]


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    steps = int(float(sys.argv[2])) if len(sys.argv) > 2 else 10 ** 7
    random.seed(int(sys.argv[3]) if len(sys.argv) > 3 else 5)
    specs = [(3, [(0, 3)], 0), (7, [(0, 4)], 0)]
    for _ in range(n):
        specs.append((random.randint(1, 6), [(random.randint(0, 3), random.randint(1, 6))
                                             for _ in range(random.randint(1, 3))], random.randint(0, 3)))
    tapes = [counter(*s) for s in specs]
    here, twin = run(M, tapes, steps), run(TWIN, tapes, steps)
    for s, r in zip(specs[:2], here[:2]):
        print('Perturbed.lean tape', s, '->', ' '.join(r), '(the halting transition is the next step)')
    print('this machine:', dict(Counter(r[0] for r in here[2:])), ' twin:', dict(Counter(r[0] for r in twin[2:])))
    print('both halt:', sum(1 for x, y in zip(here[2:], twin[2:]) if x[0] == y[0] == 'HALT'))


if __name__ == '__main__':
    main()
