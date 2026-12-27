"""How often does the window hold three or four 1s in a row at the left end?  (lean/FourOnes.lean: no halt without four.)

usage: python3 py/four_ones.py run REFILLS          the machine's own run, on the block-list map (py/blockmap.py)
       python3 py/four_ones.py lists SEED N REFILLS  N random lists of 2 to 8 done blocks of values 2 to 12
"""
import collections
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import blockmap as B  # noqa: E402

sys.setrecursionlimit(5000)
sys.set_int_max_str_digits(0)


def window(M):
    out = []
    for it in reversed(M.R[-14:]):
        if type(it) is tuple:
            out.append(it[1])
            break
        out.append(it)
    return out


def longest(T):
    """Longest run of 1s: a value v >= 1 is (10)^v, `!` is 1, `.` is 0."""
    best = c = 0
    for x in T:
        if x == "!":
            c += 1
            best = max(best, c)
        elif x == ".":
            c = 0
        elif x != 0:
            best = max(best, c + 1)
            c = 0
    return best


def show(T):
    return " ".join(str(x) if type(x) is str or x < 10 ** 6 else f"10^{len(str(x)) - 1}" for x in T)


def follow(M, refills, seen, shapes):
    n = 0
    while n < refills:
        if not B.jump(M):
            M.fast()
        T = window(M)
        r = longest(T)
        if r >= 3:
            seen[r] += 1
        if r >= 4:
            shapes.append((n, len(str(M.sweeps)) - 1, show(T)))
        if M.left and M.left[0][0] == 0:
            n += 1


def main(a):
    seen, shapes = collections.Counter(), []
    if a[0] == "run":
        M = B.Map(B.START)
        follow(M, int(a[1]), seen, shapes)
        print(f"{a[1]} refills, 10^{len(str(M.sweeps)) - 1} sweeps; visits with 3 and 4 or more in a row: {dict(seen)}")
        for s in shapes:
            print("  four in a row at refill %d, sweep 10^%d: %s" % s)
        return
    seed, n, refills = map(int, a[1:4])
    rnd = random.Random(seed)
    ends = collections.Counter()
    for _ in range(n):
        L = [rnd.randint(0, 9)] + B.D
        for _ in range(rnd.randint(2, 8)):
            L += [rnd.randint(2, 12)] + B.D
        try:
            follow(B.Map(L + [1, "!", 0]), refills, seen, shapes)
            ends["ran on"] += 1
        except B.Unknown:
            ends["window outside the rules"] += 1
    print(f"seed {seed}: {n} lists, {refills} refills each: {dict(ends)}; visits with 3, 4 in a row: {dict(seen)}")
    print("  windows with four:", collections.Counter(" ".join(s[2].split()[1:8]) for s in shapes).most_common(5))


if __name__ == "__main__":
    main(sys.argv[1:])
