#!/usr/bin/env python3
"""Print N random members of the family G of ../fourones/one_step.py as cell strings for births. usage: member_tapes.py N [SEED]"""
import random, sys
sys.path.insert(0, '../fourones')
import one_step
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1); g = one_step.family('G')
for w in sorted({g.member(5) for _ in range(int(sys.argv[1]))}): print('0' + ''.join(one_step.W[c] for c in w))
