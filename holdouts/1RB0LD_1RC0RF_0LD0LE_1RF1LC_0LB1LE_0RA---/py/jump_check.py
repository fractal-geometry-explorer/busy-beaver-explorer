"""Compare the closed forms of lean/Cycle.lean and lean/Wide.lean (vis_jump, wide_jump) and of lean/SecondCount.lean
(jump2) with the machine itself, and the second form of the list with the first.

usage: python3 holdouts/MACHINE/py/jump_check.py [LISTS]          (from the repository root; default 60)

For random digits, widths, blocks and numbers of trips the program writes the tape the theorem starts from, runs the
machine for that many visits of the right end, and compares the tape with the one the theorem names.  The proofs do
not need this; it shows that the definitions say what the README says.
"""
import random
import sys

NAME = "1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---"
TR = {(q, s): r[3 * s:3 * s + 3] for q, r in zip("ABCDEF", NAME.split("_")) for s in (0, 1)}


def run(tape, visits):
    """Start in F on the blank right of `tape`; stop when F is on the first blank cell for the `visits`-th time."""
    t = list(tape) + [0] * (8 * visits + 40)
    pos, q, end = len(tape), "F", len(tape)
    while visits:
        r = TR[q, t[pos]]
        t[pos] = int(r[0])
        pos += 1 if r[1] == "R" else -1
        q = r[2]
        if q == "F" and pos >= end and not any(t[pos:pos + 12]):
            visits -= 1
            end = pos
    return t[:pos]


def first(k, d, s, x, top):
    w = {0: [1], 1: [0], 2: [0, 1, 1, 1], 3: [0, 1, 1, 0]}
    out = list(top)
    for i in range(k, 0, -1):
        out += [0, 1, 0] * s[i] + w[d[i]]
    return out + [0, 1, 0] * (x + 1)


def second(k, d, w, s, x, top):
    out = list(top)
    for i in range(k, 0, -1):
        e = w[i]
        word = {0: [1, 0] * (2 * e + 2), 1: [1, 0] * (2 * e + 1) + [0, 0], 2: [1, 1, 1, 0] + [1, 0] * (2 * e),
                3: [1, 1, 1, 0] + [1, 0] * (2 * e - 1) + [0, 0] if e else [1]}[d[i]]
        out += [1, 0, 0] * s[i] + word
    return out + [1, 0, 0] * x + [1, 0]


def wide(k, d, w, s, x, top):
    out = list(top)
    for i in range(k, 0, -1):
        e = [1, 0] * (2 * w[i])
        out += [0, 1, 0] * s[i] + {0: e + [1], 1: e + [0], 2: [0, 1, 1] + e + [1], 3: [0, 1, 1] + e + [0]}[d[i]]
    return out + [0, 1, 0] * (x + 1)


def second_as_first(k, d, w, s, x):
    """The second form behind a cell 0, read as the first form: the same digits, blocks changed by at most one."""
    y, short = [0] * (k + 1), 0
    for i in range(k, 0, -1):
        y[i] = s[i] - short + (d[i] <= 1)
        short = int(d[i] == 3 and w[i] == 0)
    return y, x - short


def main():
    lists = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    rnd = random.Random(1)
    ok = [0, 0, 0]
    for _ in range(lists):
        k = rnd.randint(1, 4)
        t = rnd.randrange(4 ** k - 1)
        n = rnd.randint(1, 4 ** k - 1 - t)
        digit = {v: [0] + [v // 4 ** i % 4 for i in range(k)] for v in (t, t + n)}
        X = rnd.randint(1, 6)

        # first form
        def up(v, i): return v // 4 ** (i + 2) + (v // 4 ** (i + 1) + 2) // 4
        def dr(v, i): return (v // 4 ** i + 2) // 4
        B = [0] + [max(0, 2 * dr(t + n, i) + 1 - up(t, i)) + rnd.randint(0, 2) for i in range(k)]
        tapes = [first(k, digit[v], [0] + [B[i + 1] + up(v, i) - 2 * dr(v, i) for i in range(k)],
                       X + v + v // 4 + (v + 2) // 4, [1, 0, 1, 0]) for v in (t, t + n)]
        assert run(tapes[0], n) == tapes[1], ("first", k, t, n, B)
        ok[0] += 1

        w = [0] + [rnd.randint(0, 2) for _ in range(k)]
        tapes = [wide(k, digit[v], w, [0] + [B[i + 1] + up(v, i) - 2 * dr(v, i) for i in range(k)],
                      X + v + v // 4 + (v + 2) // 4, [1, 0, 1, 0]) for v in (t, t + n)]
        assert run(tapes[0], n) == tapes[1], ("wide", k, t, n, w, B)
        ok[2] += 1

        # second form
        w = [0] + [rnd.randint(0, 2) for _ in range(k + 1)]
        def tk(e, u): return (u + 3) // 4 + (u + 1 if e else u) // 4
        def loss(v, i): return (v // 4 ** i + 2) // 4 + tk(w[i + 2], v // 4 ** (i + 1))
        B = [0] + [loss(t + n, i) + 2 + rnd.randint(0, 2) for i in range(k)]
        tapes = [second(k, digit[v], w, [0] + [B[i + 1] - loss(v, i) for i in range(k)], X + 2 * v - tk(w[1], v),
                        [1, 0, 1, 0]) for v in (t, t + n)]
        assert run(tapes[0], n) == tapes[1], ("second", k, t, n, w, B)
        ok[1] += 1
        for v in (t, t + n):
            s = [0] + [B[i + 1] - loss(v, i) for i in range(k)]
            y, x = second_as_first(k, digit[v], w, s, X + 2 * v - tk(w[1], v))
            assert wide(k, digit[v], w, y, x, []) == [0] + second(k, digit[v], w, s, X + 2 * v - tk(w[1], v), [])
    print("jumps compared with the machine: first form", ok[0], "wide digits", ok[2], "second form", ok[1], "- all equal")
    print("every second-form tape behind a 0 is a first-form tape with the same digits")


if __name__ == "__main__":
    main()
