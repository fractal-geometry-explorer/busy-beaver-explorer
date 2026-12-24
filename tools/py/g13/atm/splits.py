"""How small the first block can be at a split within one round.  By lean/Cross4.lean (`halt_needs_split1`) neither
machine of the hole-wandering pair can halt before a split of a first block of exactly one cell; this looks at which
round starts [b1, ..., bk] bring such a split about in the round they start.

usage: splits.py <0|1> <k> <L> <M> <N>   N random round starts with k blocks from L to M, the last a multiple of 3
prints how many rounds have a split of a first block of 1, of at most 4 and of at most 15, and the starts with the
largest least block among those with a split of 1"""
import random
import sys

import atm

P = list(atm.MACHINES.values())[int(sys.argv[1])]


def least_split(B):
    """the least first block at a split in the round from B (None if it has no split); 'endless' if the round comes
    to the endless descent of machine 1 (blocks [5, 6] over a non-empty stack, lean/Trap.lean)"""
    S, frame, B = [], False, list(B)
    least = None
    while True:
        if frame:
            r, sep = S[-1]
            j = r // 2
            if j:
                S[-1][0] -= 2 * j; B[0] += j; B[1] += 3 * j
                continue
            if r == 0 and sep == 'S' and S[-2][0] >= 1:
                least = B[0] if least is None else min(least, B[0])
        elif B == [5, 6] and S and P['odd_loss'] == 2:
            return 'endless'
        frame = atm.step(S, frame, B, P)[1]
        if not S and not frame:
            return least


if __name__ == '__main__':
    k, L, M, N = map(int, sys.argv[2:6])
    rnd = random.Random(1)
    n1 = n4 = n15 = ns = ne = 0; ex = []
    for _ in range(N):
        B = [rnd.randint(L, M) for _ in range(k)]
        B[-1] += -B[-1] % 3
        try:
            s = least_split(B)
        except atm.Degenerate:
            print('leaves the rules', B); continue
        if s is None:
            continue
        if s == 'endless':
            ne += 1; continue
        ns += 1; n1 += s == 1; n4 += s <= 4; n15 += s <= 15
        if s == 1:
            ex.append((min(B), B))
    print('machine %s, %d blocks from %d to %d: %d rounds, %d with a split; least first block 1: %d, at most 4: %d, at most 15: %d; endless: %d'
          % (sys.argv[1], k, L, M, N, ns, n1, n4, n15, ne))
    print('  splits of 1 with the largest least block:', sorted(ex, reverse=True)[:4])
