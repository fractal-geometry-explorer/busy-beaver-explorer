#!/usr/bin/env python3
"""The numbers in lean/FrontSteps.lean and lean/FrontRows*.lean: the steps from the shapes other than the narrow one.

  front_steps.py moves     how each of the 42 other fronts uses up its words 0.3, with free numbers (a few seconds)
  front_steps.py rows      the 144 cases behind the front 0.2 2.12 (0.3)^r, r < 4 (about 25 s on 4 cores)
  front_steps.py lean      writes both, and the crossing rules, as Lean lists between the marks in the files
  front_steps.py check     every move and every row at two sizes, on the machine itself, cell by cell

Notation as in narrow_shape.py, v_rule.py. A move is: front (0.3)^(k + d) 2.m ... goes to front' (0.3)^(k + a) 2.(m + c) ... for every k and m and
whatever comes after; a stack move has a second free number j, for the words 0.3 that have been put away inside the front.
"""
import random
import re
import sys
from multiprocessing import Pool
from pathlib import Path

import v_rule
from arrivals import END
from narrow_shape import pairs
from v_rule import DELTA, F, FIVE, H, ONES, Stuck, V, X, bits, move, rules, second_loop, word

HERE = Path(__file__).parent.parent
VS = tuple(V)
NARROW = [(0, 2)]
TWELVE = [(0, 2), (2, 12)]
LIKE_NARROW = """1[1.3 0.1 0.2] 1[1.3 0.6 0.2 0.3 2.2] 1[1.3 0.6 0.2 0.3^2 0.2] 1[1.3] 1[3.2 0.3 0.1 0.3^2 2.2] 1[3.2 0.3 2.7 2.2] 1[3.2 0.3 2.7]
1[3.2 0.3^2 0.2] 1[3.2 0.3^3 2.2] 1[3.2 2.2 0.3 2.22] 1[3.2 2.2 2.22] 1[3.2 2.2^2] 1[3.2 2.7 0.2^3] 1[3.2 2.7 0.2^5] 1[3.2] 7[0.2 0.3 2.7]
7[0.2 0.3^2 0.1 2.2] 7[0.2]"""
LIKE_TWELVE = """1[1.3 0.3 2.2] 1[1.3 0.6 0.2] 1[3.2 0.3 2.2] 1[3.2 0.3^3 0.2^5] 1[3.2 2.2 2.7] 1[3.2 2.2] 7[0.2 0.3 0.5 0.2] 7[0.2 0.3 2.2 0.1 0.2^3]
7[0.2 0.3^2 2.7]"""
PUT_AWAY = """1[1.3 0.6 0.2 0.3 2.2^2] 1[1.3 0.6 0.2 2.2^2] 1[3.2 0.3 0.1 0.3 2.2] 1[3.2 0.3 0.1 0.3^2 0.1] 1[3.2 0.3 0.1] 1[3.2 0.3 2.2^2]
1[3.2 0.3^2 2.2] 1[3.2 0.3^3 0.1] 1[3.2 2.2 0.3 2.12] 1[3.2 2.2 0.3 2.2] 1[3.2 2.2 0.3^5 0.1] 1[3.2 2.2 2.10 0.2] 1[3.2 2.7 0.2^4]
1[3.2 2.7 2.2] 7[0.2 0.3 2.2 0.3 0.2] 7[0.2 0.3^3 0.1]"""
# the fronts with a number j put away: 7, then P (0.3)^j Q
STACKS = [([(0, 2)], [(0, 1)]), ([(0, 2)], [(0, 1)] + [(0, 3)] * 7 + [(0, 1)]), ([(0, 2)], [(0, 1), (0, 3), (0, 3), (0, 1)]), ([(0, 2), (2, 2)], [(0, 1)])]


def fronts(text):
    for f, body in re.findall(r"(\d)\[([^]]*)\]", text):
        ps = []
        for w in body.split():
            w, _, n = w.partition("^")
            ps += pairs(w) * int(n or 1)
        yield int(f), ps


def starts(front, d, stack=None, free=True, cap=60000):
    """the starts at the left end with all free words still there: (moves, first block, pairs) with 10^3 for k and 10^4 for j"""
    cells = [1] * (front[0] + 4) + word(front[1])
    if stack:
        cells += V * stack[0] + [VS] + V * stack[1] + word(stack[2])
    c = [], cells + ([VS] if free else []) + V * d + [0] * 3 + [1] * 3, F
    want = bool(stack) + free
    for n in range(1, cap):
        if not c[1]:
            return  # past the cells that are known
        try:
            c = move(*c)
        except Stuck:
            return
        if c[2] != F or any(c[0]) or c[1][:1] != [1] or sum(isinstance(x, tuple) for x in c[1]) != want:
            continue
        cells, at = [], ([10 ** 4] if stack else []) + [10 ** 3]
        for x in c[1]:
            assert not isinstance(x, tuple) or x == VS
            cells += list(x) * at.pop(0) if isinstance(x, tuple) else [x]
        f, *blocks = "".join(map(str, cells)).replace("01", "0 1").replace("10", "1 0").split()[:1] + re.findall("0+1+", "".join(map(str, cells)))
        yield n, len(f) - 4, [(b.count("0") - 1, b.count("1") - 3) for b in blocks]


def reduce(front, good, free=True, stack=None):
    """the least d and the first start with a front that is good: d, moves, the front, a, c"""
    for d in range(1 if stack else 0, 40 if free else 1):
        for n, f, ps in starts(front, d, stack, free):
            (z, c), ps, a = ps[-1], ps[:-1], -1000 * free
            while ps and ps[-1] == (0, 3):
                ps, a = ps[:-1], a + 1
            if z == 2 and a >= 0 and good(f, ps):
                return d, n, f, ps, a, c


def stacked(f, ps):
    """(index in STACKS, j) of a front with j at least the least one its loop can take"""
    for i, (p, q) in enumerate(STACKS):
        j = len(ps) - len(p) - len(q)
        if f == 7 and j >= (3 if i == 3 else 4) and ps == p + [(0, 3)] * j + q:
            return i, j


def one(a):
    kind, front = a
    good = {"narrow": lambda f, ps: (f, ps) == (7, NARROW), "twelve": lambda f, ps: (f, ps) == (7, TWELVE), "stack": stacked}[kind]
    return kind, front, reduce(front, good), dict(rules)


def moves(pool):
    todo = [(k, f) for k, t in (("narrow", LIKE_NARROW), ("twelve", LIKE_TWELVE), ("stack", PUT_AWAY)) for f in fronts(t) if f != (7, NARROW)]
    out = []
    for kind, front, got, r in pool.imap(one, todo, chunksize=1):
        rules.update(r)
        out.append((kind, front, got))
    out.append(("narrow loop", (7, NARROW), reduce((7, NARROW), lambda f, ps: (f, ps) == (7, NARROW))))
    out.append(("twelve loop", (7, TWELVE), reduce((7, TWELVE), lambda f, ps: (f, ps) == (7, TWELVE))))
    for r in range(4, 10):
        out.append((f"twelve end {r}", (7, TWELVE + [(0, 3)] * r), reduce((7, TWELVE + [(0, 3)] * r), lambda f, ps: (f, ps) == (7, TWELVE), free=False)))
    for i, (p, q) in enumerate(STACKS):
        good = lambda f, ps: stacked(f, ps) and stacked(f, ps)[0] == i and len(ps) > 9000
        for before, behind in ((0, 3), (1, 3)):
            got = reduce((7, p), good, stack=(before, behind, q))
            if got:
                break
        d, n, f, ps, a, c = got
        out.append((f"stack loop {i}", (before + behind, len(ps) - len(p) - len(q) - 10 ** 4), (d, n, a, c)))
    return out


def split(cells):
    """1^(f + 4) and pairs, from the cells"""
    f, rest = re.fullmatch("(1+)(.*)", "".join(map(str, cells))).groups()
    return len(f) - 4, [(len(a) - 1, len(b) - 3) for a, b in re.findall("(0+)(1+)", rest)]


def case(p, h, e, r, s, cap=20000):
    """as v_rule.case behind the front p, with h + 3 + r ones besides the 12 n: also the front, a and b it ends with"""
    c = [], [1] * 11 + word(p) + [0] * 3 + [1] * (h + 3 + r - s) + [ONES] + [1] * s + word(pairs(END[e])), F
    n1 = n2 = 0
    while not (at := second_loop(*c)):
        c, n1 = move(*c), n1 + 1
        if n1 > cap:
            raise Stuck
    i, m, rest = at
    c = X + c[0][7:], H + [VS] + V * i + [0] * 3 + [1] * m + [FIVE] + rest, v_rule.D
    while not (c[2] == F and not any(c[0]) and c[1][:1] == [1]):
        c, n2 = move(*c), n2 + 1
        if n2 > cap:
            raise Stuck
    f, ps = split([y for x in c[1] for y in (list(x) * 10 ** 3 if isinstance(x, tuple) else [x])])
    end = pairs(END[(e + 1) % 3])
    assert ps[-len(end):] == end
    (z, m2), ps, k = ps[-len(end) - 1], ps[:-len(end) - 1], 0
    while ps[-1] == (0, 3):
        ps, k = ps[:-1], k + 1
    assert z == 2
    return e, r, s, n1, i, m, n2, f, ps, k - 10 ** 3, m2 - 5 * 10 ** 3


def row(a):
    q, e, r = a
    for s in range(20, 159):
        try:
            return case(TWELVE + [(0, 3)] * q, 156, e, r, s), dict(rules)
        except Stuck:
            pass


def rows(pool):
    out = []
    for x, r in pool.imap(row, [(q, e, r) for q in range(4) for e in range(3) for r in range(12)], chunksize=1):
        rules.update(r)
        out.append(x)
    return [out[36 * q:36 * q + 36] for q in range(4)]


def tup(x):
    return "⟨" + ", ".join(map(str, x)) + "⟩"


def put(file, parts):
    path = HERE / "lean" / file
    text = path.read_text()
    for name, lines in parts:
        text, n = re.subn(rf"(def {name} : [^\n]* := \[\n)(.*?)(\]\n)", lambda m: m[1] + ",\n".join("  " + x for x in lines) + m[3], text, flags=re.S)
        assert n == 1, (file, name)
    changed = text != path.read_text()
    path.write_text(text)
    print(file, "written" if changed else "as before")


def lean(pool):
    mv, rs = moves(pool), rows(pool)
    flat = lambda front, got: tup(front + (got[0], got[1]) + tuple(got[2:]))
    part = lambda kind: [flat(f, g) for k, f, g in mv if k == kind]
    loops = [tup((p, q) + front + got) for (p, q), (k, front, got) in zip(STACKS, [x for x in mv if x[0].startswith("stack loop")])]
    stacks = [tup((flat(f, g),) + stacked(*g[2:4])) for k, f, g in mv if k == "stack"]
    put("FrontSteps.lean", [("toNarrow", part("narrow")), ("toTwelve", part("twelve")), ("toStack", stacks), ("loops", loops)])
    print("twelve:", part("twelve loop"), [flat(f, g) for k, f, g in mv if k.startswith("twelve end")])
    for q in range(4):
        put(f"FrontRows{q}.lean", [("rows", map(tup, rs[q]))])
    text = (HERE / "lean" / "VRule.lean").read_text()
    word_ = lambda w: "[" + ", ".join("OI"[x] for x in w) + "]"
    for (right, q, u, w), got in rules.items():
        assert not got or f"⟨.{'LR'[right]}, .{'ABCDEF'[q]}, {word_(u)}, {word_(w)}, {word_(got[0])}, {got[1]}⟩" in text, "a crossing rule that VRule.lean does not have"


def cells(f, ps, k, m, tail):
    return [1] * (f + 4) + word(ps) + V * k + [0] * 3 + [1] * (m + 3) + tail


def reaches(a):
    """the machine itself, cell by cell, from one tape to the other, F on the leftmost 1 in both"""
    tape, want = a
    pad = 60
    end = pad + len(want)
    tape, p, q = [0] * pad + tape + [0] * (len(want) + 400), pad, F
    for t in range(1, 3 * 10 ** 7):
        x, right, q = DELTA[q, tape[p]]
        tape[p] = x
        p += 1 if right else -1
        if q == F and p <= pad and tape[p]:
            i = tape.index(1)
            if i == p and tape[p:p + len(want)] == want and not any(tape[p + len(want):]):
                return True
    return False


def check(pool):
    rnd, jobs = random.Random(1), []
    mv, rs = moves(pool), rows(pool)
    for kind, front, got in mv:
        for size in (0, 3):
            tail = [0] + [rnd.randrange(2) for _ in range(30)] + [1]
            m = 5 * size
            if kind.startswith("stack loop"):
                (p, w), (i, i2), (d, _, a, c) = STACKS[int(kind[-1])], front, got
                ps, ps2 = (p + [(0, 3)] * (size + x) + w for x in (i, i2))
                jobs.append((cells(7, ps, size + d, m, tail), cells(7, ps2, size + a, m + c, tail)))
            elif not (kind.startswith("twelve end") and size):
                d, _, f, ps, a, c = got
                jobs.append((cells(*front, size + d, m, tail), cells(f, ps, size + a, m + c, tail)))
    print(len(jobs), "tapes for the moves, with random cells behind the long block")
    for q, part in enumerate(rs):
        for e, r, *_, f, ps, a, b in part:
            for n in (0, 2):
                jobs.append((cells(7, TWELVE, q, 12 * n + 156 + r, word(pairs(END[e]))), cells(f, ps, n + a, 5 * n + b, word(pairs(END[(e + 1) % 3])))))
    got = pool.map(reaches, jobs, chunksize=2)
    print(sum(got), "of", len(jobs), "starts reach the tape that their move or row says")
    assert all(got)


if __name__ == "__main__":
    with Pool(4) as pool:
        what = "".join(sys.argv[1:])
        if what == "moves":
            for x in moves(pool):
                print(*x)
        elif what == "rows":
            for q, part in enumerate(rows(pool)):
                for x in part:
                    print(q, *x)
        elif what == "lean":
            lean(pool)
        elif what == "check":
            check(pool)
        else:
            print(__doc__)
