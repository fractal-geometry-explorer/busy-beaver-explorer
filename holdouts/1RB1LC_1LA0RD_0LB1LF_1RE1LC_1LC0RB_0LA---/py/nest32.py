"""nest32.py: the whole table 1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA--- as a stack of 3/2 counters.

    python3 py/nest32.py check [N]     the rules against the table on N random words (default 20000)
    python3 py/nest32.py run [N]       the three runs by the rules alone, N stages (default 30000): does a level run out of blocks?

The rules are proved in lean/Nest.lean.  A state is (levels, M, L).  Right of the head stands 0 1^M w(L), with w([]) = blank and w(N :: L) = 1 0 1^N w(L).  Left of it stand
the levels, innermost first: a level is (n, s), n blocks 001 in front of a junction of form s mod 3 (0: `0 1`, 1: `0`, 2: `0 1 1`,
read leftwards), behind which the next level starts.  The last level is the main block; its end is the left end of the tape.
"""
import sys


class Empty(Exception):
    """A level that has no blocks left was asked for one."""


def turn(lv):
    """The head goes to the end of the innermost level and back: the junction moves on, and every third time it takes a block of
    the level behind."""
    n, s = lv[0]
    if len(lv) == 1:
        lv[0] = (n, 1 - s); return
    if s == 1:
        take(lv)
    lv[0] = (n, (s + 1) % 3)


def take(lv):
    n, s = lv[1]
    if n == 0:
        raise Empty
    lv[1] = (n - 1, s)


def step(lv, M, L):
    """One rule.  Changes lv, returns (M, L, knee); knee is the number of blocks if the main block is converted."""
    n, s = lv[0]
    if M == 2 and not L:                            # 0 1 1 is a block
        lv[0] = (n + 1, s); return 0, L, None
    if M >= 2:                                      # two 1s become a block
        lv[0] = (n + 1, s); turn(lv); return M - 2, L, None
    if L and M == 1:                                # 0 1 1 0 is a block and a 0
        lv[0] = (n + 1, s); return L[0], L[1:], None
    if L:                                           # 0 1 0: a new level
        lv.insert(0, (0, 0)); return L[0], L[1:], None
    q, L = (1, []) if M == 0 else (0, [2])          # the right end: the blocks become 1s
    while True:
        n, s = lv[0]
        if len(lv) == 1:
            return q, L, n
        q += 3 * n
        if s == 1:                                  # a new start of the same level
            take(lv); lv[0] = (0, 1); return q + 3, L, None
        lv.pop(0); L = [q + 1] + L; q = 0
        if s == 0:                                  # back to the level behind
            turn(lv); return 0, L, None


def word(M, L):
    w = [1] * M
    for N in L:
        w += [1, 0] + [1] * N
    return w


def eats(lv, M, L):
    """The rule for M >= 2 as often as it leaves at least one 1, at once; returns M."""
    i = (M - 1) // 2
    if i < 2:
        return M
    n, s = lv[0]
    if len(lv) == 1:
        lv[0] = (n + i, (s + i) % 2)
    else:                                           # the junction goes from form 1 to form 2 so many times
        k = (s + i + 1) // 3 - (s + 1) // 3; b, r = lv[1]
        if b < k:
            raise Empty
        lv[0] = (n + i, (s + i) % 3); lv[1] = (b - k, r)
    return M - 2 * i


def check(count, seed=1, longest=150):
    """Random words: the visits of the table up to the next conversion against the rules, the word there and the blocks gained."""
    import random
    import stage32
    rnd = random.Random(seed); far = 10 ** 7; ok = skipped = 0
    while ok < count:
        L0 = [rnd.randint(1, 11) for _ in range(rnd.randrange(4))]; j = rnd.randrange(6)
        lv = [(far, 0)]; M, L = j, L0; knee = None; top = 0
        while knee is None and top <= longest:
            try:
                M, L, knee = step(lv, M, L)
            except Empty:
                break
            top = max(top, M + sum(L) + 3 * sum(n for n, _ in lv[:-1]))
        if knee is None:
            skipped += 1; continue
        Y = [0] + word(j, L0); gain = 0
        while True:
            conv, _, _, c, d, Z = stage32.visit(Y); Z = stage32.trim(Z); gain += d - c
            if conv:
                break
            Y = [0] + Z
        if (word(M, L), knee - far) != (Z, gain):
            sys.exit('differs: %s' % ((j, L0, M, L, knee - far),))
        ok += 1
    print('%d random words agree (%d more left out: longer than %d cells or a level ran out of blocks)' % (ok, skipped, longest))


STARTS = (('A', 3825, 23, 1), ('B', 186, 6, 0), ('D', 140, 5, 1))      # lean/Rungs.lean: the word 1, m blocks, left end


def run(count):
    """The three runs by the rules, from one conversion of the main block to the next."""
    for q, at, m, e in STARTS:
        M, L = 1, []; deep = 0; low = None; ms = []
        for k in range(count):
            if e and m < 3:
                sys.exit('start %s: %d blocks at stage %d' % (q, m, k))
            lv, M = ([(2, 0)], 3 * m - 1 + M) if e else ([(0, 1)], 3 * m + 3 + M)
            peak = most = 0; knee = None
            while knee is None:
                M, L, knee = step(lv, eats(lv, M, L), L)
                deep = max(deep, len(lv)); b = lv[-1][0]
                if b > peak:
                    peak = b
                most = max(most, peak - b)
            m, e = knee, lv[0][1]; ms.append(m)
            if most and (low is None or peak * low[1] < low[0] * most):
                low = (peak, most, k)
        print('start %s: %d stages, no level runs out of blocks; m has %d bits at the end, at most %d levels, least blocks / used %.2f (stage %d)'
              % (q, count, m.bit_length(), deep, low[0] / low[1], low[2]))
        yield ms


if __name__ == '__main__':
    a = sys.argv[1:]
    if a[:1] == ['check']:
        check(int(a[1]) if len(a) > 1 else 20000)
    elif a[:1] == ['run']:
        list(run(int(a[1]) if len(a) > 1 else 30000))
    else:
        sys.exit(__doc__)
