"""Validation: rediscover a far-end potential for DeepMind's INT16 (cryptids PR 108, the trio of
1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC), then check it by brute force on random configurations.

usage: python3 dm_int16.py [k]     (default k = 2, the size of DeepMind's 7-state automaton)
"""
import os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from srsrank import Prob, prove

W = 'W'   # the left wall (exact)
B, C = 'B', 'C'
# INT16 = SRS18 minus the growing wall rules G1, G101 (DeepMind, SolutionPart2.lean, stepINT16)
R16 = [('H1', B, [0, W], [], C, [1, W], []), ('H3a', B, [1, W], [0], C, [1, W], []),
       ('H3b', B, [1, W], [1], C, [1, W], []), ('H2', B, [1, 0, 1, W], [], C, [1, W], [0, 0]),
       ('B1', B, [0, 0], [], C, [0], [0]), ('B2', B, [0, 1], [], B, [], [1, 0]),
       ('B3', B, [1, 1], [], C, [], [0, 0]), ('B4', B, [1, 0, 0], [], C, [1], [0, 0]),
       ('B5', B, [1, 0, 1, 0], [], C, [1], [1, 0, 0]), ('B6', B, [1, 0, 1, 1], [], B, [], [0, 1, 0, 0]),
       ('C1', C, [], [0, 1], B, [0], [0]), ('C2', C, [], [0, 0, 0], B, [0], [0, 1]),
       ('C3', C, [], [0, 0, 1], C, [1, 1, 0], []), ('C4', C, [], [1, 0, 1], B, [1, 1, 0], []),
       ('C5', C, [], [1, 0, 0, 0], C, [1, 1, 1, 0], []), ('C6', C, [], [1, 0, 0, 1], C, [0, 1, 1, 0], [])]


def step(m, L, R):
    for name, mm, Lp, Rp, m2, Lq, Rq in R16:
        if mm != m:
            continue
        ex = Lp and Lp[-1] == W
        lp, lq = [x for x in Lp if x != W], [x for x in Lq if x != W]
        if (ex and len(L) != len(lp)) or L[:len(lp)] != lp or R[:len(Rp)] != Rp:
            continue
        return (m2, lq + L[len(lp):], Rq + R[len(Rp):]), len(R) == len(Rp)
    return None


def main(k):
    p = Prob([B, C], [0, 1], W, 'X', [r[1:] for r in R16], k)
    print(f"k = {k}: {len(p.inst)} rule instances")
    st, _ = prove(p, [r[0] for r in R16], far=True)
    if not st:
        return
    q = st[0][1]

    def phi(m, L, R):
        L = tuple(L) + (W,) * (k + 1)
        R = tuple(R) + ('X',) * (k + 1)
        t = sum(q.get(('L', 0) + L[i:i + k + 1], 0) for i in range(len(L) - k - 1) if L[i] != W)
        t += sum(q.get(('R', 0) + R[i:i + k + 1], 0) for i in range(len(R) - k - 1) if R[i] != 'X')
        return t + q.get(('H', m, 0, 0) + L[:k] + ('|',) + R[:k], 0)

    random.seed(5)
    bad = steps = touches = 0
    for _ in range(20000):
        c = (random.choice('BC'), [random.randint(0, 1) for _ in range(random.randint(0, 12))],
             [random.randint(0, 1) for _ in range(random.randint(0, 12))])
        while (r := step(*c)) is not None:
            c2, touch = r
            d = phi(*c2) - phi(*c)
            steps += 1
            touches += touch
            bad += d > 0 or (touch and d > -1)
            c = c2
    print(f"brute-force check: {steps} steps from 20,000 random configurations, {touches} touch the last cell, "
          f"{bad} violations")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 2)
