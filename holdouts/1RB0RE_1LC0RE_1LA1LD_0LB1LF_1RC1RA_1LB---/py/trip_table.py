"""The whole trip table of 1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB--- on the list of blocks, checked on the raw machine.

At a visit of the right end the tape is  s1 (01)^n1 s2 (01)^n2 ... sk (01)^nk 0011 B>  on blank tape, with
separators of one cell; the list is [[s1, n1], ..., [sk, nk]] and s1 = 1 (a tape that starts with `(01)^n` is
read as [1, n-1]).  `step` applies one trip: eight rules, named as in the README.  It returns (None, None) for a
list no rule covers.

usage: python3 trip_table.py run STEPS            every trip of the raw run from blank tape against the table
       python3 trip_table.py random SEED COUNT    random small lists: the table against one raw trip; for lists
                                                  no rule covers, what the raw machine does
"""
import random
import sys
from collections import Counter

M = "1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---"
TR = {}
for q in range(6):
    for b in range(2):
        p = M[q * 7 + b * 3:q * 7 + b * 3 + 3]
        TR[q, b] = None if p[0] == '-' else (int(p[0]), 1 if p[1] == 'R' else -1, ord(p[2]) - 65)


def parse(s):
    """Tape without the end marker and without leading blanks -> the list."""
    items, i = [], len(s)
    while i > 0:
        n = 0
        while i >= 2 and s[i - 2:i] == "01":
            n += 1
            i -= 2
        if i == 0:
            items.append([1, n - 1])
            break
        items.append([int(s[i - 1]), n])
        i -= 1
    items.reverse()
    return items


def render(items):
    return "".join(str(s) + "01" * n for s, n in items)


def norm(it):
    while it and it[0] == [0, 0]:
        del it[0]
    if it and it[0][0] == 0:
        it[0] = [1, it[0][1] - 1]
    return it


def step(items):
    it = [list(x) for x in items]
    k = len(it) - 1
    i = k
    while it[i][1] % 2 == 1:            # cross the odd blocks
        if it[i][0] == 1:               # an odd block behind a separator 1
            if i == 0:
                it[0][1] += 2
                for m in range(1, k + 1):
                    it[m][0] = 1
                it.append([0, 2])
                return "overflow", it
            if it[i - 1][1] >= 1:
                it[i - 1][1] -= 1
                it[i][0] = 0
                it[k][1] += 3
                return "drain-odd1", norm(it)
            return None, None
        i -= 1
    j = i                               # the first even block
    if j == 0:
        it[0][1] += 1
        for m in range(1, k + 1):
            it[m][0] = 1
        it.insert(0, [1, 1])
        it.append([0, 2])
        return "rebuild-left", it
    if it[j][0] == 0:
        if it[j - 1][1] >= 1:
            it[j - 1][1] -= 1
            it[k][1] += 3
            return "drain", it
        if it[j - 1][0] == 1:           # `1 0` in front of the even block: both cells go
            it[k][1] += 3
            if j - 1 == 0:
                del it[0]
            else:
                it[j - 2][1] += it[j][1]
                del it[j - 1:j + 1]
            return "unwall", norm(it)
        it[j][0] = 1
        it[j][1] += 1
        for m in range(j + 1, k + 1):
            it[m][0] = 1
        del it[j - 1]
        it.append([0, 2])
        return "rebuild", it
    if it[j - 1][1] >= 2:
        it[j - 1][1] -= 2
        it[j][0] = 0
        it[j][1] += 1
        it[k][1] += 3
        return "drain2", it
    if it[j - 1] == [1, 1]:             # `1 01 1` in front of the even block becomes `01`
        it[k][1] += 3
        if j - 1 == 0:
            del it[0]
        else:
            it[j - 2][1] += 1 + it[j][1]
            del it[j - 1:j + 1]
        return "merge", it
    return None, None


def raw_trip(items, maxsteps=10 ** 6):
    s = render(items) + "0011"
    t = [0] * 60 + [int(c) for c in s] + [0] * 400
    pos = hi = 60 + len(s)
    q = 1
    for n in range(maxsteps):
        x = TR[q, t[pos]]
        if x is None:
            return "halt", n
        t[pos], pos, q = x[0], pos + x[1], x[2]
        if pos < 3 or pos > len(t) - 3:
            return "far", n
        if pos > hi:
            hi = pos
            if q == 1 and t[pos - 4:pos] == [0, 0, 1, 1]:
                return "visit", "".join(map(str, t[:pos - 4])).lstrip("0")
    return "long", None


def run(steps):
    t = [0] * (2 * steps // 1000 + 400000)
    pos = hi = len(t) // 2
    q = 0
    prev = None
    count = Counter()
    for n in range(steps):
        x = TR[q, t[pos]]
        if x is None:
            print("HALT", n)
            break
        t[pos], pos, q = x[0], pos + x[1], x[2]
        if pos > hi:
            hi = pos
            if q == 1 and t[pos - 4:pos] == [0, 0, 1, 1]:
                s = "".join(map(str, t[:pos - 4])).lstrip("0")
                if prev is not None:
                    it = parse(prev)
                    name, new = step(it) if render(it) == prev else ("unparsed", None)
                    if new is not None and render(new).lstrip("0") == s:
                        count[name] += 1
                    else:
                        count["MISMATCH " + str(name)] += 1
                        print("MISMATCH", name, it, "->", parse(s))
                prev = s
    print(sum(count.values()), "trips:", dict(count))


def rand(seed, total):
    random.seed(seed)
    count = Counter()
    example = {}
    for _ in range(total):
        k = random.randint(2, 5)
        it = [[1, random.randint(0, 6)]] + [[random.randint(0, 1), random.randint(0, 6)] for _ in range(k - 1)]
        it[-1][1] = random.randint(2, 7)
        if parse(render(it)) != it:
            continue
        name, new = step(it)
        r = raw_trip(it)
        if name is None:
            i = len(it) - 1
            while it[i][1] % 2 == 1 and it[i][0] == 0:
                i -= 1
            key = ("no rule", "stop block " + ("odd" if it[i][1] % 2 else "even") + " behind %d" % it[i][0],
                   "left of it %d:%d" % tuple(it[i - 1]), "raw: " + r[0])
        else:
            good = r[0] == "visit" and r[1] == render(new).lstrip("0")
            key = (name, "agrees" if good else "MISMATCH")
        count[key] += 1
        example.setdefault(key, it)
    for key in sorted(count):
        print(count[key], *key, "| e.g.", example[key])


if __name__ == "__main__":
    if sys.argv[1] == "run":
        run(int(float(sys.argv[2])))
    else:
        rand(int(sys.argv[2]), int(sys.argv[3]))
