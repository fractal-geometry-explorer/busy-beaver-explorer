"""The complete visit map of 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---, halt included: the Python mirror of `visit` in
lean/Rebuild.lean, where it is proved for every list (`visit_ok`, `halts_iff`).

A list is (k, ps): k the last counter, ps the pairs (separator right of a counter, the counter), nearest first.  The
carry walks left.  bl holds the counters it has crossed, nearest first; v is the first of them (k if there is none).

  at a separator, v odd                                  v even
  0           cross the next counter                     counter c >= 1 beyond: it loses 1, visit over
                                                         c = 0: rebuild from v (slot or merge)
  1           counter c >= 1 beyond: it loses 1, over    v loses 1, visit over
              c = 0, then 0 and a counter d:
                v becomes v + d + 1, go on beyond d
              c = 0, then 1: HALT
  left end    a new counter 0, rebuild from it           rebuild from v

usage: python3 visit.py random N      against the machine, halts included, on N random lists
       python3 visit.py run N         against counters.py on the first N visits from blank tape
"""
import random
import sys

from counters import machine_next, step, tape

HALT, STUCK = "HALT", "STUCK"


def rebuild(k, bl, w, left):
    """v gains w + 1, every separator to its right becomes 1, k gains 1, a new last counter 2 (bl[0] = v)"""
    if not bl:
        return 2, [(0, k + w + 2)] + left
    return 2, [(0, k + 1)] + [(1, b) for b in reversed(bl[1:])] + [(1, bl[0] + w + 1)] + left


def back(bl):
    return [(0, b) for b in reversed(bl)]


def scan(k, bl, ps):
    while True:
        v = bl[0] if bl else k
        if not ps:
            return rebuild(k, bl, 0, []) if v % 2 == 0 else rebuild(k, [0] + bl, 0, [])
        (s, c), rest = ps[0], ps[1:]
        if v % 2 == 1:
            if s == 0:
                bl, ps = [c] + bl, rest
            elif c >= 1:
                return k + 3, back(bl) + [(0, c - 1)] + rest
            elif rest and rest[0][0] == 1:
                return HALT
            else:
                d = rest[0][1] if rest else 0
                if bl:
                    bl = [v + d + 1] + bl[1:]
                else:
                    k += d + 1
                ps = rest[1:]
        elif s == 1:
            if not bl:
                return k + 2, [(0, c)] + rest
            return STUCK if v == 0 else (k + 3, back(bl[1:]) + [(0, v - 1), (0, c)] + rest)
        elif c >= 1:
            return k + 3, back(bl) + [(0, c - 1)] + rest
        elif rest and rest[0][0] == 0 and rest[0][1] >= 1:
            return rebuild(k, bl, 0, [(1, rest[0][1] - 1)] + rest[1:])
        elif len(rest) >= 2 and rest[0][0] == 0 and rest[1][0] == 0:
            return rebuild(k, bl, rest[1][1], rest[2:])
        else:
            return STUCK


def red(c, ps):
    """the same tape without an empty counter that has a separator 0 on its right and a 1 (or the end) on its left"""
    if not ps:
        return c, []
    (s, d), rest = ps[0], ps[1:]
    d, rest = red(d, rest)
    if s == 0 and d == 0:
        if not rest:
            return c, []
        if rest[0][0] == 1:
            return c + rest[0][1] + 1, rest[1:]
    return c, [(s, d)] + rest


def visit(k, ps):
    r = scan(k, [], ps)
    return r if r in (HALT, STUCK) else red(*r)


def lists(k, ps):
    return [c for _, c in reversed(ps)] + [k], [str(s) for s, _ in reversed(ps)]


def check_random(n):
    rnd = random.Random(7)
    halts = 0
    for _ in range(n):
        k, ps = red(rnd.randint(1, 8), [(rnd.choice((0, 0, 1)), rnd.choice((0, 0, 1, 1, 2, 3, 4, 5, 7, 8)))
                                        for _ in range(rnd.randint(0, 8))])
        r = visit(k, ps)
        out, _ = machine_next(tape(*lists(k, ps)))
        assert r != STUCK and out == (r if r == HALT else tape(*lists(*r))), (k, ps, r, out)
        halts += r == HALT
    print("%d random lists agree with the machine, %d of them halts, none stuck" % (n, halts))


def check_run(n):
    k, ps = 2, [(0, 2)]
    cs, ss = lists(k, ps)
    for _ in range(n):
        k, ps = visit(k, ps)
        cs, ss, _, _ = step(cs, ss)
        assert lists(k, ps) == (cs, ss)
    print("%d visits from blank tape agree with counters.py" % n)


if __name__ == "__main__":
    {"random": check_random, "run": check_run}[sys.argv[1]](int(float(sys.argv[2])))
