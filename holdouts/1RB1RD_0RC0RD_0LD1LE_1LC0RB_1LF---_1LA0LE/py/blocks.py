"""Block rules of 1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE, their closed form, and checks against the machine.

usage: python3 blocks.py rules SEED N    check N random single rules against the machine
       python3 blocks.py runs SEED N     check N random whole runs (needs ../c/blocks and ../c/events compiled)
       python3 blocks.py form N          check the closed form of a pass (`nxt`) against passmap.step on N random events
       python3 blocks.py merge SEED N    start N random runs a little before each far restart, count how many reach it

A tape is (10)^X1 0^Z1 (10)^X2 0^Z2 ... followed by one of
  ('E', S, x, y)       an event: (10)^x 0^y and the head on the new blank cell in state C
  ('F', S, a, z, R)    a front: (10)^a 0^z, the head in state D, then R = b0, s1, b1, s2, ... for (10)^b0 1^s1 (10)^b1 ...
where S lists the walls and their buffers (X, Z).  Z = -1 stands for a buffer overrun by one 0: (10)^(X-1) 1.
"""
import os
import random
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
C = os.path.join(HERE, "..", "c")
MACHINE = "1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE"
T = {}
for i, t in enumerate(MACHINE.split("_")):
    for r in (0, 1):
        s = t[3 * r:3 * r + 3]
        T["ABCDEF"[i], r] = None if s[0] == "-" else (int(s[0]), 1 if s[1] == "R" else -1, s[2])


class Halt(Exception):
    """a sweep met a buffer of -1"""


class NotCovered(Exception):
    """a tiny tape the rules leave out"""


# ---------------------------------------------------------------- the rules
def norm(R):
    """Merge the ones around an empty block; a last block of n >= 1 pairs before the blank is n - 1 pairs and a 1."""
    R, i = list(R), 2
    while i < len(R):
        if R[i] == 0 and i + 1 < len(R):
            R[i - 1] += R[i + 1]
            del R[i:i + 2]
        elif R[i] == 0:
            del R[i]
        else:
            i += 2
    if len(R) % 2 == 1 and R[-1] >= 1:
        R[-1] -= 1
        R.append(1)
        if len(R) > 2 and R[-2] == 0:
            return norm(R)
    return R


def shrink(S, by):
    return S[:-1] + ((S[-1][0], S[-1][1] - by),) if S else ()


def left(S, x, rest):
    """The sweep reaches the left end of a run of x pairs that stands right after the buffers S."""
    Z = S[-1][1] if S else None
    if Z == -1:
        raise Halt()
    if Z == 1:                                         # the sweep goes on over the wall
        X = S[-1][0]
        if x == 1:
            if rest[0] != 2 or rest[1] < 1:
                raise NotCovered()
            return left(S[:-1], X, norm([0, 2, 2, 1, rest[1] - 1] + rest[2:])[1:])
        return left(S[:-1], X, norm([0, 2, 1, 1, x - 2] + rest)[1:])
    if Z == 3:                                         # the buffer is used up: the front goes on after the wall
        return ("F", S[:-1], S[-1][0] + 1, 0, tuple(norm([x - 1] + rest)))
    return ("F", shrink(S, 3), 1, 0, tuple(norm([x - 1] + rest)))


def one(S, R):
    """A front with a single pair turns back: the buffer loses one 0."""
    if S and S[-1][1] == -1:
        if len(R) < 3 or R[2] < 1:
            raise NotCovered()
        return ("F", S[:-1], S[-1][0] + 1, 0, tuple(norm(R[:2] + [R[2] - 1] + R[3:])))
    if S and S[-1][1] == 1:
        return ("F", S[:-1], S[-1][0] + 1, 0, tuple(R))
    return ("F", shrink(S, 1), 1, 0, tuple(R))


def step(st):
    if st[0] == "E":
        _, S, x, y = st
        return left(S, x, [2, y // 2, 1])
    _, S, a, z, R = st
    b = R[0]
    if b >= 2:                                         # cycles
        k = b // 2
        return ("F", S, a + k, z + 2 * k, (b - 2 * k,) + tuple(R[1:]))
    if b == 0:
        if len(R) == 1:                                # nothing ahead
            if a >= 2:
                return ("F", S, a - 1, 0, tuple(norm([z // 2 + 1, 1])))
            return one(S, norm([0, 1, z // 2, 1]) if z else [0, 2])
        s = R[1]
        if s > 2:
            return ("F", S, a, z + 2, (0, s - 2) + tuple(R[2:]))
        if s == 2:
            return ("F", S, a, z + 2, tuple(R[2:]) if len(R) > 2 else (0,))
        if len(R) == 2:                                # a last 1: the pass is over
            return ("E", S, a, z + 2)
        if a >= 2:
            return ("F", S, a - 1, 0, tuple(norm([z // 2 + 2, 1, R[2] - 1] + list(R[3:]))))
        return one(S, norm([0, 1, z // 2 + 1, 1, R[2] - 1] + list(R[3:])))
    if len(R) == 2 and R[1] == 1:
        return ("F", S, a + 1, z + 2, (0,))
    if R[1] == 2 and len(R) > 2:                       # reset before a separator 11
        return ("F", S, a, 0, tuple(norm([z // 2 + 2, 2, R[2] - 1] + list(R[3:]))))
    return ("F", S + ((a, z - 1),), 1, 0, (0, R[1] + 1) + tuple(R[2:]))   # restart: a new wall and buffer


# ---------------------------------------------------------------- the closed form of a pass
def v2(n):
    return (n & -n).bit_length() - 1


def nxt(N, q):
    """One pass on (N, q), N = x + y/2 - 2 and q = y/2; None if it ends in a restart (Lean: `pass`)."""
    p = N - 2 - q
    j = v2(p)
    if q - j < -1:
        return None
    t = (p >> j) + q - j + 2
    r = v2(t)
    return N + 2 + r, ((t >> r) + 5) // 2


FAR = [(164917633293320, 6), (2270368501379637189, 3)]


# ---------------------------------------------------------------- checks against the machine
def word(X, Z):
    return [1, 0] * X + [0] * Z if Z >= 0 else [1, 0] * (X - 1) + [1]


def tape(st):
    S, last = st[1], (st[2], st[3])
    lt = [c for XZ in S + (last,) for c in word(*XZ)]
    rt = [c for i, v in enumerate(st[4] if st[0] == "F" else ()) for c in ([1, 0] * v if i % 2 == 0 else [1] * v)]
    return lt, "C" if st[0] == "E" else "D", rt


def reaches(st, target, maxn=60000, pad=4000):
    """Does the machine from st reach target (or halt, for target 'HALT')?"""
    lt, q, rt = tape(st)
    t, p = [0] * pad + lt + rt + [0] * pad, pad + len(lt)
    if target != "HALT":
        L, Q, R = tape(target)
        L = L[next((i for i, c in enumerate(L) if c), len(L)):]
        while R and R[-1] == 0:
            R.pop()
    for _ in range(maxn):
        x = T[q, t[p]]
        if x is None:
            return target == "HALT"
        t[p], p, q = x[0], p + x[1], x[2]
        if target != "HALT" and q == Q and t[p:p + len(R)] == R and t[p - len(L):p] == L \
                and not any(t[:p - len(L)]) and not any(t[p + len(R):]):
            return True
    return False


def check_rules(seed, n):
    rnd = random.Random(seed)
    ok = bad = skipped = 0
    for _ in range(n):
        big = rnd.random() < 0.5
        S = tuple((rnd.randint(1, 14 if big else 4), rnd.choice([-1] + list(range(1, 13 if big else 5))))
                  for _ in range(rnd.randint(0, 2)))
        if rnd.random() < 0.4:
            st = ("E", S, rnd.randint(1, 20 if big else 3), 2 * rnd.randint(1, 9 if big else 3))
        else:
            R = [rnd.randint(0, 9 if big else 2)]
            for _ in range(rnd.randint(0, 2)):
                R += [rnd.randint(1, 7), rnd.randint(1, 9 if big else 3)]
            st = ("F", S, rnd.randint(1, 9 if big else 3), 2 * rnd.randint(0, 9 if big else 3), tuple(norm(R)))
        if st[0] == "F" and st[3] == 0 and st[4][0] == 1 and not (len(st[4]) == 2 and st[4][1] == 1) and st[2] < 1:
            continue
        try:
            nx = step(st)
        except Halt:
            nx = "HALT"
        except NotCovered:
            skipped += 1
            continue
        good = reaches(st, nx)
        ok += good
        bad += not good
        if not good:
            print("MISMATCH", st, nx)
    print(f"{ok} rules agree, {bad} disagree, {skipped} not covered")


def runs_of(cells):
    """Cells as the tokens that c/events.c prints."""
    out, i = [], 0
    while i < len(cells):
        j = i
        if cells[i:i + 2] == [1, 0]:
            while cells[j:j + 2] == [1, 0]:
                j += 2
            out.append(f"a{(j - i) // 2}")
        else:
            while j < len(cells) and cells[j] == cells[i] and cells[j:j + 2] != [1, 0]:
                j += 1
            out.append(("o" if cells[i] else "z") + str(j - i))
        i = j
    return out


def check_runs(seed, n, events=12):
    rnd = random.Random(seed)
    ok = bad = halts = forever = 0
    for _ in range(n):
        big = rnd.random() < 0.5
        st = []
        for _ in range(rnd.randint(0, 3)):
            st += [rnd.randint(1, 30 if big else 6), rnd.randint(1, 25 if big else 5)]
        st += [rnd.randint(1, 30 if big else 8), 2 * rnd.randint(1, 20 if big else 5)]
        a = subprocess.run([os.path.join(C, "blocks"), "check", str(events)] + list(map(str, st)),
                           capture_output=True, text=True, check=True).stdout.split("\n")[:-1]
        end = a.pop() if a[-1] in ("HALT", "RIGHT", "LEFT", "ODD") else ""
        model = []
        for line in a:
            v = list(map(int, line.split()))
            model.append(runs_of([c for i in range(0, len(v), 2) for c in word(v[i], v[i + 1])]))
        k = len(model) + (end == "HALT")
        toks = [("a" if i % 2 == 0 else "z") + str(v) for i, v in enumerate(st)]
        real = []
        if k:
            for line in subprocess.run([os.path.join(C, "events"), str(k)] + toks, capture_output=True, text=True,
                                       check=True).stdout.strip().split("\n"):
                real.append("HALT" if line.startswith("HALT") else line.split(":")[1].split())
        good = real == model + (["HALT"] if end == "HALT" else [])
        ok += good
        bad += not good
        halts += end == "HALT"
        forever += end in ("RIGHT", "LEFT")
        if not good:
            print("MISMATCH", st)
    print(f"{ok} runs agree ({halts} halt, {forever} run off for ever), {bad} disagree")


def check_form(n, seed=1):
    import passmap
    rnd = random.Random(seed)
    bad = restarts = 0
    for _ in range(n):
        x, y = rnd.randint(6, 10 ** rnd.randint(1, 12)), 2 * rnd.randint(1, 10 ** rnd.randint(0, 11))
        a, b = passmap.step(x, y), nxt(x + y // 2 - 2, y // 2)
        restarts += a is None
        bad += (a and (a[0] + a[1] // 2 - 2, a[1] // 2)) != b
    print(f"{n} events, {restarts} restarts, {bad} disagreements")


def check_merge(seed, n):
    rnd = random.Random(seed)
    for N0, q0 in FAR:
        hit = 0
        for _ in range(n):
            N = N0 - rnd.choice([1000, 4000]) - rnd.randint(0, 60)
            st = (N, rnd.choice([rnd.randint(3, N // 2), rnd.randint(3, 10 ** rnd.randint(1, 13))]))
            while st and st[0] < N0:
                st = nxt(*st)
            hit += st == (N0, q0) and nxt(*st) is None
        print(f"restart at N = {N0}, q = {q0}: reached from {hit} of {n} random starts")


if __name__ == "__main__":
    cmd, args = sys.argv[1], [int(v) for v in sys.argv[2:]]
    {"rules": check_rules, "runs": check_runs, "form": check_form, "merge": check_merge}[cmd](*args)
