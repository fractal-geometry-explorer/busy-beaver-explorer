#!/usr/bin/env python3
"""Right end of 1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC: the packed tail (1 4)^k 1 3, then blank.

1. Crossing lemma. A trip that reaches the tail at a pair boundary with pending value p crosses all of it and
   leaves (2+p) (1 4)^k 1 3. Proof: BR crosses each pair (1, 4) and pushes 5, then the pair (1, 3) and pushes 4, then
   meets 0 0 0 (case C), which adds 1 to the last entry. FL turns each 5 into fl_block(5) = [2, 1], adding the
   pending value to the first: the first 5 gives [2+p, 1] and sets the pending value to 2, every later 5 gives
   [4, 1] and leaves it at 2, and T = [1] becomes [3]. So the output is [2+p, 1] [4, 1]^k [3], that is
   (2+p) (1 4)^k 1 3, for every k. Checked below against the rules for k <= 40 and all short pair prefixes.
2. No halt in or past the tail: a halt needs BR to stop at 0 0 x with x >= 1, and the tail has no 0.
   The only halt that touches the tail is a stop at 0 0 right before it. A lone 1 right before the tail, on the
   pair grid, makes BR stop on its first 4: that changes the tail but is not a halt.
3. Census of the real run: how trips meet the tail.

usage: python3 right_end.py [trips]   (default 20000; about 30 s)
"""
import itertools
import os
import sys
from collections import Counter

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'py'))
import stack  # noqa: E402


def tail_start(M):
    i = len(M) - 2
    assert M[i:] == [1, 3], M[-6:]
    while i >= 2 and M[i - 2:i] == [1, 4]:
        i -= 2
    return i


def check_lemma(kmax=40):
    n = 0
    for c in range(1, 8):
        for m in range(3):
            for us in itertools.product(range(8), repeat=m):
                pre = [x for u in us for x in (1, u)]
                for k in range(kmax + 1):
                    tail = [1, 4] * k + [1, 3]
                    out = stack.pass_map(c, pre + tail)
                    assert out == stack.pass_ref(c, pre + tail)
                    full = [out[0]] + out[1]
                    # pending value when BR reaches the tail: 0 at the start, +3 per entry 1, else 2
                    p = 0
                    for x in [c] + [u + 1 for u in us]:
                        p = p + 3 if x == 1 else 2
                    assert full[-(2 * k + 3):] == [2 + p] + tail, (c, us, k, full[-12:])
                    n += 1
    print(f'crossing lemma: {n} cases (c 1..7, up to 2 pairs before the tail, k 0..{kmax}) agree with pass_ref')


def census(trips):
    mode, L, M = stack.INIT[0], list(stack.INIT[1]), list(stack.INIT[2])
    while not (mode == 'BR' and len(L) == 1):
        mode, L, M = stack.step(mode, L, M)
    c = L[0]
    while M and M[-1] == 0:
        M.pop()
    full = inside = 0; before = Counter(); first_inside = []
    for t in range(1, trips + 1):
        ts = tail_start(M)
        j = 0
        while j < len(M) and M[j] == 1:
            j += 2
        if j >= len(M):
            full += 1
        elif j >= ts:
            inside += 1; first_inside.append(t)
        elif j >= ts - 2:
            before[(ts - j, tuple(M[j:ts]))] += 1
        c, M = stack.pass_map(c, M)
    k = (len(M) - tail_start(M) - 2) // 2
    print(f'{trips} trips: {full} cross the whole tail, {inside} stop inside it (trips {first_inside[:5]}),'
          f' tail length k = {k} at the end')
    print('stops 1 or 2 entries before the tail (distance, entries):', dict(sorted(before.items())))


if __name__ == '__main__':
    check_lemma()
    census(int(sys.argv[1]) if len(sys.argv) > 1 else 20000)
