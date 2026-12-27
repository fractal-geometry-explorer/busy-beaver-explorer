"""Two-block tapes [2B + D, B] (D = 0, 8, 16) chosen so that the first descent lasts exactly s eras, s = 250 to 1400:
run to the next two-block tape and record the most blocks and the smallest last block (as W / last).

  python3 deep.py [tapes]
"""
import random
import sys
from collections import Counter

import era

rng = random.Random(0)
most, worst = Counter(), 0
for _ in range(int(sys.argv[1]) if len(sys.argv) > 1 else 800):
    D, s = rng.choice([0, 8, 16]), rng.randrange(250, 1400)
    B = 2 - D // 2 + ((2 * rng.getrandbits(200) + 1 + (1 << 260)) << s)
    R = [2 * B + D, B]
    W = era.weight(R)
    assert W % 4 == 0
    m = 2
    while True:
        R = era.nxt_rl(R)
        assert R is not None and min(R) >= 1, (D, B)
        m = max(m, len(R))
        if len(R) == 2:
            break
        worst = max(worst, W // R[-1])
    most[m] += 1
print("most blocks:", dict(most), " largest W / last block:", worst)
