"""The complete list rule of 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA--- at the visits of the right end, and the small
list that is left of it at the visits of the left end.

A list is (p, n, D): the prefix p (0: blank, 1: a single 1), the first block n, and for each digit from left to right
[d, e, b]: the digit d, its width e and the block b on its right.

usage: list_model.py random SEED COUNT   one trip from random lists, against the machine
       list_model.py events COUNT        the own run: the small list against the trip rules, COUNT left-end visits
"""
import random
import sys
from collections import Counter

M = "1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---"
# remainder mod 6 of the block between the digits d and d', as F[d, d' // 2], and of the last block after digit d
F = {(0, 0): 7, (0, 1): 5, (1, 0): 5, (1, 1): 3, (2, 0): 4, (2, 1): 2, (3, 0): 2, (3, 1): 0}
H = [1, 2, 4, 5]
START = (192, None, [3, 1, 2, 2, 1, 0], [192, 448, 88, 112, 32], 0, 1)   # after visit 225,750


class Bad(Exception):
    """A list the rules do not cover."""


def tape(S):
    p, n, D = S
    t = [1] * p + [0, 1, 0] * n
    for d, e, b in D:
        t += ([0, 1, 1] if d > 1 else []) + [1, 0] * (2 * e) + [1 - d % 2] + [0, 1, 0] * b
    return t


def norm(S):
    """Read digits of width 0 at the left end as part of the prefix or of the first block."""
    p, n, D = S
    D = [list(z) for z in D]
    while D and n == 0 and D[0][1] == 0 and (D[0][0] == 1 or (D[0][0] == 0 and p == 0)):
        if D[0][0] == 1:
            p, n = 0, D[0][2] + p
        else:
            p, n = 1, D[0][2]
        D.pop(0)
    return p, n, D


def step(S):
    """One trip: the next list and the kind of the trip (A, B: lean/Wide.lean; P: tripd_A at the prefix; L1, L2, L3:
    lean/LeftEnd.lean; a * marks a new digit at the right end)."""
    p, n, D = S
    D = [list(z) for z in D]
    j = len(D)
    while j and D[j - 1][0] == 3:
        j -= 1
    carried, D = D[j:], D[:j]
    new = []                                    # the carried digits become 0; empty blocks between them disappear
    for _, e, b in carried:
        if new and new[-1][2] == 0:
            new[-1][1] += e + 1
            new[-1][2] = b
        else:
            new.append([0, e, b])
    if D and carried and D[-1][2] == 0:
        raise Bad("empty block behind the digit that steps")
    copies = sum(z[2] for z in carried) + (D[-1][2] if D else n)
    gain, birth = 1, False                      # copies the last block gains on top of the one of every carried block
    if D and D[-1][0] in (0, 2):
        kind = "A"
        D[-1][0] += 1
    elif D and len(D) == 1 and n == 0:
        kind = "L2" if p else "L3"
        birth = copies % 2 == (0 if p else 1)
        if not p:
            D[0][1] -= 1
        p = 1 - p
        D[0][0] = 0
        D[0][2] += 1
    elif D:
        left = D[-2][2] if len(D) > 1 else n
        if left == 1 and len(D) > 1 and D[-2][0] in (0, 2):     # the two digits are one (runout_read)
            _, e, b = D.pop()
            D[-1] = [D[-1][0] + 1, D[-1][1] + e + 1, b]
            return step((p, n, D + carried))
        if left < 2:
            raise Bad("digit 1 with a block of %d" % left)
        kind = "B"
        D[-1][0] = 2
        D[-1][2] += 1
        if len(D) > 1:
            D[-2][2] -= 2
        else:
            n -= 2
    elif p:
        kind, p = "P", 0
    else:
        kind, p, birth = "L1", 1, copies % 2 == 1
    if kind[0] == "L" and not birth:
        gain = 2
    for z in new:
        z[2] += 1
    if new:
        new[-1][2] += gain
    elif D:
        D[-1][2] += gain
    else:
        n += gain
    if birth:
        new.append([1, 0, 1])
        kind += "*"
    return norm((p, n, D + new)), kind


def jump(S):
    """As many trips at once as leave the first digit unchanged and no inner block empty before a carry."""
    p, n, D = S
    k = len(D)
    if k < 2:
        return S, 0
    val, a = [], 0
    for d, _, _ in D:
        a = 4 * a + d
        val.append(a)
    goal = (D[0][0] + 1) * 4 ** (k - 1) - 1
    for i in range(1, k - 1):
        cycles = (D[i][2] - F[D[i][0], D[i + 1][0] // 2]) // 6
        goal = min(goal, (4 * (val[i - 1] + cycles) + 4) * 4 ** (k - 1 - i) - 1)
    if goal <= val[-1]:
        return S, 0
    new = [goal >> (2 * (k - 1 - i)) & 3 for i in range(k)]
    E = []
    for i, (d, e, b) in enumerate(D):
        cycles = (goal >> (2 * (k - i))) - (val[i - 1] if i else 0)
        if i < k - 1:
            b += F[new[i], new[i + 1] // 2] - F[d, D[i + 1][0] // 2] - 6 * cycles
        else:
            b += H[new[i]] - H[d] + 6 * cycles
        E.append([new[i], e, b])
    return (p, n, E), goal - val[-1]


def advance(S):
    T, n = jump(S)
    if n:
        return T, n, "jump"
    T, kind = step(S)
    return T, 1, kind


def left_event(st):
    """One left-end visit in the small list.  st = (N, lead, e, u, ux, s): first block 4N; widths e of the digits;
    u[i]: number of left-end visits after which the block between digits i and i+1 is empty; ux: the same count for
    the growing last block; s: 1 if the next visit makes no new digit; lead: None, or the visits left until the
    digit behind the prefix is used up (its block u[0] waits meanwhile)."""
    N, lead, e, u, ux, s = st
    e, u = list(e), list(u)
    if lead is None:
        N -= 1
    else:
        lead -= 1
    start = 0 if lead is None else 1
    u = u[:start] + [a - 1 for a in u[start:]]
    ux += 1
    if s == 0:
        u.append(ux)
        e.append(0)
        ux = 0
    s ^= 1
    if lead == 0:
        N = 3 * u.pop(0) - (3 * e.pop(0) + 1) // 2
        lead, start = None, 0
        if N <= 0:
            raise Bad("first block used up before its digit")
    e2, u2, z = e[:start + 1], u[:start], 0
    for a, w in zip(u[start:], e[start + 1:]):
        if a == 0:
            e2[-1] += w + 1
            z += 1
        else:
            u2.append(a << (2 * z))
            e2.append(w)
    ux <<= 2 * z
    if lead is None and N == 0:
        if e2[0] % 2 == 0:
            raise Bad("even width at the end of a first block")
        lead = 2 * e2[0] + 1
        u2 = u2[:1] + [4 * a for a in u2[1:]]
        ux *= 4
    return N, lead, e2, u2, ux, s


def same(S, st):
    """Is the list S (just after a left-end visit) the one the small list st describes?"""
    p, n, D = S
    N, lead, e, u, ux, s = st
    off = 0 if lead is None else 1
    ok = [z[1] for z in D][off:] == e[off:] and ((p == 1 and n == 4 * N) if lead is None else n == 0)
    for i in range(off, len(u)):
        ok = ok and D[i][2] - F[D[i][0], D[i + 1][0] // 2] == 6 * (2 * 4 ** (i - off) * u[i] - 1)
    return ok and D[-1][2] == (1 if s else 12 * 4 ** (len(e) - 1 - off) * ux + 1)


def machine(cells, limit=10 ** 7):
    """Run from the head in F right of the cells to the next visit of the right end; the tape there, or None (halt)."""
    n = 400
    t = [0] * n + cells + [0] * 400
    p = hi = n + len(cells)
    q = 5
    for _ in range(limit):
        r = M[7 * q + 3 * t[p]:]
        if r[0] == "-":
            return None
        t[p] = int(r[0])
        p += 1 if r[1] == "R" else -1
        q = ord(r[2]) - 65
        hi = max(hi, p)
        if q == 5 and p == hi and not t[p]:
            return "".join(map(str, t[:p])).lstrip("0")
    raise RuntimeError("no visit")


def random_check(seed, count):
    rnd = random.Random(seed)
    seen, wrong = Counter(), 0
    for _ in range(count):
        D = [[rnd.choice([0, 1, 2, 3, 3, 3]), rnd.choice([0, 0, 1, 2]), rnd.randint(0, 7)] for _ in range(rnd.randint(0, 3))]
        if D:
            D[-1][2] = rnd.randint(3, 9)
        S = norm((rnd.randint(0, 1), rnd.choice([0, 0, 1, 2, 3, 4]) if D else rnd.randint(4, 9), D))
        got = machine(tape(S))
        try:
            T, kind = step(S)
        except Bad:
            seen["not covered, " + ("halts" if got is None else "goes on")] += 1
            continue
        seen[kind] += 1
        wrong += got != "".join(map(str, tape(T))).lstrip("0")
    print(dict(seen), "wrong:", wrong)


def events(count):
    """The own run with the trip rules (jumps between carries), compared with the small list at each left-end visit."""
    S, visits, st, done = (0, 15, []), 11, None, 0
    while done < count:
        S, n, kind = advance(S)
        visits += n
        if kind[0] != "L":
            continue
        if st is not None:
            st = left_event(st)
            done += 1
            if not same(S, st):
                print("differs at visit", visits)
                return
        elif visits == 225750:
            st = START
            assert same(S, st)
    print(done, "left-end visits agree; visits of the right end: about 2^%d" % (visits.bit_length() - 1))


if __name__ == "__main__":
    if sys.argv[1] == "random":
        random_check(int(sys.argv[2]), int(sys.argv[3]))
    else:
        events(int(sys.argv[2]))
