"""Steered runs of the tail model: change the countdown X at each reset by a random delta and see whether every
excursion still comes back as `Good` says ('exit cells': it comes back with other cells; 'halt': the machine halts
inside the carry).  The head part between excursions is proved for every X >= 36 (`reset_map`), so a 'halt' here is
a halt of the real machine from the steered configuration.

usage: python3 tail_steer.py own|twin DELTAS RESETS RUNS      e.g.  tail_steer.py own -4,0,4 14 60
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tailhash as th  # noqa: E402

which, deltas = sys.argv[1], [int(x) for x in sys.argv[2].split(',')]
R, runs = int(sys.argv[3]), int(sys.argv[4])
fails = 0
for seed in range(runs):
    rnd = random.Random(seed)
    X, T = th.start(which)
    H = th.Hash()
    seq = []
    try:
        for r in range(R):
            d = rnd.choice(deltas) if r > 0 else 0
            X += d
            seq.append(d)
            X, T = th.phase(H, X, T)
    except th.Fail as e:
        fails += 1
        print('seed %d: %s at reset %d, deltas %s' % (seed, e, len(seq), seq), flush=True)
print('fails', fails, 'of', runs)
