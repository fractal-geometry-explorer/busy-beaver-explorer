"""1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA as a program on a list of block lengths (lean/Blocks.lean).

State (L, K, Z), a sample of the tape with C on the last 0: L = [(o1, z1), (o2, z2), ...] are the blocks of ones and
the gaps right of them, nearest the long block first, so the tape is  ... 1^o2 0^z2 1^o1 0^z1 1^K 0^Z.
`next_state` is one round (Lean: `next`); it returns None where the machine halts.

usage: python3 py/blocks.py --check       20,000 random states against the machine, then the phases from blank tape
                                          against results/phases.tsv
       python3 py/blocks.py K o1 z1 ...   run a list from a phase start (Z = 1) and print each phase, up to 40
"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
# (write, move, next) for state*2+read; states A..F = 0..5; E reading 1 is the halt
TB = [(1, 1, 1), (0, -1, 5), (1, 1, 2), (1, 1, 1), (0, 1, 3), (0, 1, 2),
      (1, -1, 4), (1, -1, 5), (1, -1, 3), None, (0, -1, 1), (1, -1, 0)]


def op(L, k):
    """One sweep at a block of length k >= 3 with the list L on its left."""
    if not L:
        return ([], k - 1) if k % 2 == 0 else ([(2, 3)], k - 3)
    (o, z), R = L[0], L[1:]
    if z == 1:                                  # the gap closes: the blocks join
        return R, k + o - 1
    if k % 2 == 0:
        return [(o, z - 1)] + R, k - 1
    if z == 2:                                  # carry: the next block, one longer, is swept the same way
        M, o2 = op(R, o + 1)
        if o2 == 0:
            return [(M[0][0], M[0][1] + 4)] + M[1:], k - 3
        return [(o2, 4)] + M, k - 3
    if z <= 4:
        return [(o + z - 2, 3)] + R, k - 3
    return [(2, 3), (o, z - 4)] + R, k - 3


def next_state(L, K, Z):
    if K == 0:                                  # the long block is used up: the next block takes its place
        (o, z), L = L[0], L[1:]
        K, Z = o, Z + z
    if Z % 2 == 0:
        return None
    if K == 2:                                  # end of a phase: the zeros become the long block
        if L and L[0][1] == 1:
            return L[1:], Z + 5 + L[0][0], 1
        return ([(L[0][0], L[0][1] - 1)] + L[1:] if L else []), Z + 5, 1
    L, K = op(L, K)
    return L, K, Z + 4


def cells(L, K, Z):
    w = []
    for o, z in reversed(L):
        w += [1] * o + [0] * z
    return w + [1] * K + [0] * Z


def machine(w):
    """Run the machine from C on the last cell of w to C on a new last 0; None at a halt."""
    t = [0] * 60 + w
    hi = p = len(t) - 1
    t += [0] * 400
    s, start = 2, True
    while True:
        r = t[p]
        if not start and s == 2 and r == 0 and p >= hi:
            return t[t.index(1):hi + 1]
        start = False
        if TB[s * 2 + r] is None:
            return None
        t[p], d, s = TB[s * 2 + r]
        p += d
        hi = max(hi, p)


def phases(L=(), K=2):
    s = (list(L), K, 1)
    while True:
        s = next_state(*s)
        if s is None:
            yield None
            return
        if s[2] == 1:
            yield s


def check():
    rnd = random.Random(1)
    halts = 0
    for _ in range(20000):
        L = [(rnd.choice([2, 2, 3, 4, 5, 6]), rnd.choice([1, 2, 2, 2, 3, 4, 5, 6, 7])) for _ in range(rnd.randint(0, 5))]
        K, Z = rnd.choice([0, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10]), rnd.randint(1, 12)
        if K == 0 and not L:
            continue
        s, m = next_state(L, K, Z), machine(cells(L, K, Z))
        halts += s is None
        assert (s is None and m is None) or (s and cells(*s) == m), (L, K, Z, s)
    print(f"20,000 random states: every round equals the machine ({halts} halts)")
    tab = [ln.split("\t") for ln in open(os.path.join(HERE, "../results/phases.tsv")) if ln[0].isdigit()]
    K0 = 2
    for row, s in zip(tab[:14], phases()):
        assert (int(row[1]), int(row[2])) == (s[1] - 2 * K0, len(cells(s[0], 0, 0))), row
        K0 = s[1]
    print("phases 1 to 14 from blank tape equal results/phases.tsv")


if __name__ == "__main__":
    if sys.argv[1:] == ["--check"]:
        check()
    elif len(sys.argv) > 1:
        a = list(map(int, sys.argv[1:]))
        for n, s in zip(range(1, 41), phases(zip(a[1::2], a[2::2]), a[0])):
            print(n, "HALT" if s is None else f"K = {s[1]}, blocks nearest first: " + " ".join(f"{o}_{z}" for o, z in s[0]))
    else:
        print(__doc__)
