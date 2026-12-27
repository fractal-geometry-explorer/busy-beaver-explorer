"""1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF: is the supply of the long unit like a random walk?

Reads the file of gaps between groups of size 1 written by c/unit_groups_run.c.  Each gap g stands for g groups with
total d = 2, so it changes the long unit by 6 - g (in threes).  If sums over blocks of k gaps have a variance that grows
like k, the walk forgets its past, and from height x it ever falls to 0 with chance about exp(-2 x mean/variance).

    python3 unit_walk.py GAPS HEIGHT
"""
import math
import sys
import numpy as np

if __name__ == '__main__':
    s = 6 - np.fromfile(sys.argv[1], dtype=np.uint8).astype(float)
    x = float(sys.argv[2])
    for k in (1, 10, 100, 1000, 10000, 50000):
        b = s[:len(s) // k * k].reshape(-1, k).sum(1)
        t = 2 * b.mean() / b.var()
        print(f'blocks of {k:5} gaps: mean {b.mean() / k:.4f}, variance {b.var() / k:.4f} per gap; '
              f'log10 of the chance from {x:.0f}: {-t * x / math.log(10):.0f}')
