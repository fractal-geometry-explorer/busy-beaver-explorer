#!/usr/bin/env python3
"""The numbers in lean/VRule.lean: from the narrow shape 1^11 0.2 (0.3)^k 2.m END to the next return, V = m + 10 k.

  v_rule.py lean      the lists `rules` and `rows` of lean/VRule.lean (about 15 s); compared with the file
  v_rule.py check     36 rows, two values of k and m each: the machine itself reaches, cell by cell, the tape the row says

A side of the tape is a list of tokens, nearest first: a cell 0 or 1, or a word repeated n times (a tuple). `move` makes one step, or takes the
head across a repeated word if one copy of it is crossed in the same state (`crossing`), with up to three cells carried along. This is
`CrossRun.run` in Lean. A case has two such runs, around the loop `loopB`: before it the long block of 12 n + 135 + r ones is cut as
1^(135 + r - s) (1^12)^n 1^s, with the smallest s for which both runs work.
"""
import re
import sys
from pathlib import Path

from arrivals import END, step as arrive
from list_map import TM
from narrow_shape import pairs

DELTA = {(q, b): (int(t[0]), t[1] == "R", "ABCDEF".index(t[2]))
         for q, row in enumerate(TM.split("_")) for b, t in enumerate((row[:3], row[3:])) if t[0] != "-"}
bits = lambda s: [int(x) for x in s]
word = lambda ps: [x for z, c in ps for x in [0] * (z + 1) + [1] * (c + 3)]
V, W, X, H = bits("0111111"), bits("101111101111"), bits("101111"), bits("000111111")
NARROW, ONES, FIVE = [(0, 2)], (1,) * 12, (1,) * 5
D, F = 3, 5
rules = {}


class Stuck(Exception):
    pass


def crossing(right, q, u, w):
    """one copy of w crossed in state q with u carried along: (what is left behind, steps) or None"""
    key = right, q, tuple(u), w
    if key not in rules:
        rules[key] = None
        l, r, s = (list(u), list(w), q) if right else (list(w), list(u), q)
        for n in range(1, 1500):
            if not r or (s, r[0]) not in DELTA:
                break
            a, go_right, s = DELTA[s, r.pop(0)]
            if go_right:
                l.insert(0, a)
            elif l:
                r[:0] = [l.pop(0), a]
            else:
                break
            near, far = (l, r) if right else (r, l)
            if s == q and not far and near[:len(u)] == list(u):
                rules[key] = tuple(near[len(u):]), n
                break
    return rules[key]


def move(l, r, q):
    for right, ahead, behind in ((True, r, l), (False, l, r)):
        if ahead and isinstance(ahead[0], tuple):
            for n in range(0 if right else 1, 6):
                u = behind[:n]
                if len(u) < n or any(isinstance(x, tuple) for x in u):
                    break
                got = crossing(right, q, u, ahead[0])
                if got:
                    behind = u + [got[0]] + behind[n:]
                    return (behind, ahead[1:], q) if right else (ahead[1:], behind, q)
    if not r:
        return l, [0], q
    if isinstance(r[0], tuple) or (q, r[0]) not in DELTA:
        raise Stuck
    a, right, s = DELTA[q, r[0]]
    if right:
        return [a] + l, r[1:], s
    if l and isinstance(l[0], tuple):
        raise Stuck
    return l[1:], [l[0] if l else 0, a] + r[1:], s


def second_loop(l, r, q):
    """(i, m, what follows) if the tape is X W^n | H V^i 000 1^m ..., where the second loop starts"""
    if q != D or r[:9] != H or l[:6] != X or l[6:7] != [tuple(W)]:
        return None
    r, i, m = r[9:], 0, 0
    while r[:7] == V:
        r, i = r[7:], i + 1
    if not i or r[:5] != [0, 0, 0, 1, 1]:
        return None
    r = r[3:]
    while r[0] == 1:
        r, m = r[1:], m + 1
    return i, m, r


def case(e, r, s):
    c, n1, n2 = ([], word([(0, 8)])[1:] + word(NARROW) + [0] * 3 + [1] * (135 + r - s) + [ONES] + [1] * s + word(pairs(END[e])), F), 0, 0
    while not (at := second_loop(*c)):
        c, n1 = move(*c), n1 + 1
    i, m, rest = at
    c = X + c[0][7:], H + [tuple(V)] + V * i + [0] * 3 + [1] * m + [FIVE] + rest, D
    while not (c[2] == F and not any(c[0]) and c[1][:1] == [1]):
        c, n2 = move(*c), n2 + 1
    return s, n1, i, m, n2


def rows():
    out = []
    for e in range(3):
        for r in range(12):
            for s in range(20, 125):
                try:
                    found = case(e, r, s)
                    break
                except Stuck:
                    pass
            n, k = 10 ** 6, 10 ** 5
            (f, front), e2, k2, m2 = arrive((7, (((0, 2), 1),)), e + 1, k, 12 * n + r - 10 * k)
            assert e2 == (e + 1) % 3 + 1 and all(q == 1 for _, q in front)
            out.append((e, r) + found + (f, [p for p, _ in front], k2 - n + 11, m2 - 5 * n + 55))
    return out


def lean():
    data = rows()
    crossing(True, 2, (), tuple(V)), crossing(False, 0, (1, 0), tuple(V))  # used in the rounds and in loopB
    text = lambda w: "[" + ", ".join("OI"[x] for x in w) + "]"
    keys = sorted((k for k in rules if rules[k]), key=lambda k: (not k[0], len(k[2]), k[1:]))
    a = ",\n".join(f"  ⟨.{'LR'[k[0]]}, .{'ABCDEF'[k[1]]}, {text(k[2])}, {text(k[3])}, {text(rules[k][0])}, {rules[k][1]}⟩" for k in keys)
    b = ",\n".join("  ⟨" + ", ".join(map(str, x)) + "⟩" for x in data)
    file = (Path(__file__).parent.parent / "lean" / "VRule.lean").read_text()
    print(a + "\n\n" + b)
    used = set(re.findall(r"^  (⟨\.[LR], .*⟩)", file, re.M))
    print("rows as in lean/VRule.lean:", b in file, "- all its rules found:", bool(used) and used <= {x.strip(" ,") for x in a.split("\n")})


def check():
    for e, r, *_, f, front, a, b in rows():
        for k in (1, 7):
            v = 12 * (17 + k) + r
            m, n = v - 10 * k, v // 12 - 11
            want = bits("1" * (f + 4)) + word(front) + V * (n + a) + [0] * 3 + [1] * (5 * n + b + 3) + word(pairs(END[(e + 1) % 3]))
            tape = [1] * 11 + word(NARROW) + V * k + [0] * 3 + [1] * (m + 3) + word(pairs(END[e]))
            pad = 200
            tape, p, q, t = [0] * pad + tape + [0] * 2000, pad, F, 0
            first = pad  # leftmost 1, or right of it
            while True:
                x, right, q = DELTA[q, tape[p]]
                tape[p] = x
                p += 1 if right else -1
                t += 1
                first = min(first, p)
                if q == F and tape[p]:
                    while not tape[first]:
                        first += 1
                    if first == p and tape[p:p + len(want)] == want and not any(tape[p + len(want):]):
                        break
                assert t < 10 ** 7, (e, r, k)
    print("72 starts reach the tape of their row")


if __name__ == "__main__":
    {"lean": lean, "check": check}.get("".join(sys.argv[1:]), lambda: print(__doc__))()
