#!/usr/bin/env python3
"""Write lean/GrayRuns.lean: how one carry (state A on a tail, `1 1 0 0` on its left) meets the first block of the tail.

    python3 holdouts/1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA---/py/gen_grayruns.py

A block (10)^D s with D odd and s = 0 turns the head back.  One with D even and s = 1 lets it through, and the head stands
before the next block just as it stood before this one; `even_out` is the way back.  lean/GrayTail.lean puts them together."""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', '..', 'tools', 'py'))
from bbtools import symtm  # noqa: E402

MS = '1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA---'
RUNS = [
    ('odd_run', 'L 1 1 0 0 A> (1010)^d 1 0 0 R', 'L D> 1 0 1 0 1 (0101)^d 1 0 R',
     'The carry turns behind an odd block that ends in 0.'),
    ('even_in', 'L 1 1 0 0 A> (1010)^d+1 1 R', 'L 1 1 (1001)^d+1 1 0 0 A> R',
     'The carry crosses an even block that ends in 1 and stands before the next block as it stood before this one.'),
    ('even_out', 'L 1 1 (1001)^d 1 0 D> 0 0 0 1 0 S', 'L D> 1 0 1 0 1 (0101)^d 0 0 1 0 S',
     'The way back over that block.')]


def main():
    out = [symtm.prove(MS, n, a, b, doc=doc, rotate=True, count_first=True, max_seg=16)[0] for n, a, b, doc in RUNS]
    hdr = ('One carry at the first block of the tail, for every size of the block and every tape around it; written by '
           '`py/gen_grayruns.py` (bbtools.symtm.prove).')
    with open(os.path.join(HERE, '..', 'lean', 'GrayRuns.lean'), 'w') as f:
        f.write(symtm.rules_file('Machine', 'H129771', out, hdr))


if __name__ == '__main__':
    main()
