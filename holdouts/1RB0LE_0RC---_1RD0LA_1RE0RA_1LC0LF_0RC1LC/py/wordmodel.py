"""The word model of 1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC, and its check against the machine.

Cut the tape into 4-cell words starting 3 cells right of the left end of the visited tape (which moves only at
the rare visits of the head, 2 cells at a time; the tape always starts 1 0 1 there).  Write  x = 1111,  y = 1010,  z = 0101,  m = 1011.  Each time the head, in state E, steps onto
the blank cell after a tape that ends in `x m` (an *E0 moment*), the tape reads

    1 0 1   V   u   m        V: a word that ends in z (the wall),   u: a word over {x, y} that ends in x.

Between two E0 moments the head makes a double bounce (left, right, left, right) and the right end moves 4 cells.
This file states what one double bounce does to (V, u) and checks it.

Rule D (u contains `yy`, and the rightmost `yy` is not at the very start of u).  Take the rightmost maximal
run y^j with j >= 2.
    j >= 3:   y^j            ->  y^(j-3)
    j  = 2:   y x^i y y x    ->  x y^i        (i >= 1; the y in front and the x behind are part of the pattern)
Then append `y x y x` to u.  V does not change.

Rule T (u contains no `yy`, V = V0 z, and V0 is empty or ends in `x`, `xz`): the turn at the wall.
    the first letter c of u moves into the wall:  V := V0 c' z  with c' = x for c = x and c' = z for c = y;
    in the rest of u every  x^i y  becomes  x y^i ;  the last `x y x` becomes `x x y x y x y x`;
    then rule D is applied once, without the appended `y x y x`... (see `turn`).

Everything else (the rightmost `yy` at the start of u, or a wall that ends differently) is an event at the wall;
the model does not cover it and `check` lists these events.

usage:
    wordmodel.py random [N] [SEED]   rule D against the machine on N random words (cell-by-cell double bounces)
    wordmodel.py run [STEPS]         the run from blank tape: every pair of consecutive E0 moments up to STEPS
                                     (default 2.4e6) is classified as D, T or an event at the wall
"""
import random
import re
import sys

MACHINE = "1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC"
T = {}
for _i, _g in enumerate(MACHINE.split("_")):
    for _r in (0, 1):
        _t = _g[3 * _r:3 * _r + 3]
        T[(_i, _r)] = None if _t[0] == "-" else (int(_t[0]), 1 if _t[1] == "R" else -1, ord(_t[2]) - 65)
WORD = {"x": "1111", "y": "1010", "z": "0101", "m": "1011"}
NAME = {v: k for k, v in WORD.items()}
E = 4


def cells(w):
    return "".join(WORD[c] for c in w)


def rewrite(u):
    """Rule D without the appended letters; None when it does not apply."""
    k = u.rfind("yy")
    if k < 0:
        return None
    e, s = k + 2, k
    while s > 0 and u[s - 1] == "y":
        s -= 1
    if e - s >= 3:
        return u[:s] + "y" * (e - s - 3) + u[e:]
    mm = re.search(r"y(x+)yy$", u[:e])
    if mm and u[e:e + 1] == "x":
        return u[:mm.start()] + "x" + "y" * len(mm.group(1)) + u[e + 1:]
    return None


def rule_d(u):
    r = rewrite(u)
    return None if r is None else r + "yxyx"


def flip(u):
    return re.sub(r"(x+)y(?!y)", lambda mm: "x" + "y" * len(mm.group(1)), u)


def turn(V, u):
    """Rule T; None when it does not apply."""
    if "yy" in u or not V.endswith("z"):
        return None
    f = flip(u[1:])
    if not f.endswith("xyx"):
        return None
    r = rule_d(f[:-3] + "xxyxyxyx")
    if r is None:
        return None
    return V[:-1] + ("x" if u[0] == "x" else "z") + "z", r


def double_bounce(u, V="z", max_steps=10 ** 7):
    """One double bounce of the machine itself from the E0 moment (V, u); returns the next u, or a string that
    says what else happened."""
    pre = "0" * 40 + "101" + cells(V)
    tape = bytearray(int(ch) for ch in pre + cells(u + "m") + "0" * 400)
    p = len(pre) + 4 * len(u) + 4
    hi, s = p, E
    for _ in range(max_steps):
        t = T[(s, tape[p])]
        if t is None:
            return "HALT"
        tape[p] = t[0]
        p += t[1]
        s = t[2]
        if p < 40:
            return "LEFT"
        if p > hi:
            hi = p
            if s == E and (p - len(pre)) % 4 == 0:
                body = "".join(map(str, tape[len(pre):p]))
                o = "".join(NAME.get(body[i:i + 4], "?") for i in range(0, len(body), 4))
                if o.endswith("xm") and set(o[:-1]) <= set("xy"):
                    return o[:-1]
    return "TIMEOUT"


def check_random(n=3000, seed=1):
    rnd = random.Random(seed)
    ok = skipped = 0
    for _ in range(n):
        g = []
        for _ in range(rnd.randint(4, 9)):
            g.append("x" * rnd.choice([1, 1, 1, 1, 2, 3, 4]) + "y" * rnd.choice([1, 1, 1, 1, 1, 2, 3, 4, 5]))
        u = "xyxyxy" + "".join(g) + "xy" * rnd.randint(0, 3) + "x"
        want = rule_d(u)
        if want is None:
            skipped += 1
            continue
        got = double_bounce(u)
        assert got == want, (u, got, want)
        ok += 1
    print(f"rule D equals the machine's double bounce on {ok} random words ({skipped} words without `yy` skipped)")


def e0_moments(steps):
    """(step, V, u) at the E0 moments of the run from blank tape, from the first one after step 396,499."""
    size = 1 << 16
    tape = bytearray(size)
    p = size // 2
    lo = hi = p
    s = 0
    for n in range(steps):
        t = T[(s, tape[p])]
        tape[p] = t[0]
        p += t[1]
        s = t[2]
        if p < lo:
            lo = p
        elif p > hi:
            hi = p
            if s == E and n > 396499 and (p - lo - 3) % 4 == 0 and tape[p - 8:p] == b"\1\1\1\1\1\0\1\1":
                body = "".join(map(str, tape[lo + 3:p]))
                o = "".join(NAME.get(body[i:i + 4], "?") for i in range(0, len(body), 4))[:-1]
                k = len(o)
                while k > 0 and o[k - 1] in "xy":
                    k -= 1
                if len(o) - k >= 12 and set(o[:k]) <= set("xz"):
                    yield n + 1, o[:k], o[k:]


def check_run(steps=2400000):
    prev = None
    count = {"D": 0, "T": 0}
    for n, V, u in e0_moments(steps):
        if prev is not None:
            pn, pV, pu = prev
            if V == pV and rule_d(pu) == u:
                count["D"] += 1
            elif turn(pV, pu) == (V, u):
                count["T"] += 1
            else:
                print(f"event at the wall between steps {pn} and {n}:  {pV} | {pu[:30]}...  ->  {V} | {u[:30]}...")
        prev = (n, V, u)
    print(f"up to step {steps}: {count['D']} double bounces follow rule D, {count['T']} follow rule T")


if __name__ == "__main__":
    a = sys.argv[1:]
    if a and a[0] == "random":
        check_random(*(int(v) for v in a[1:]))
    elif a and a[0] == "run":
        check_run(*(int(float(v)) for v in a[1:]))
    else:
        print(__doc__)
