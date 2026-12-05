"""Run the joint machine J next to X and Y and check, at every step of J, that X and Y are where `Pair.lean` says.

X = 1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD, Y = 1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---.  J's table is the one in
`cert.py` (and `lean/Joint.lean`).  After n steps of J, X has made n + 1 steps and Y some m >= n, and their tapes are
J's with a mark (2) read as 1 by X and as 0 by Y; in J's state 7, Y has a 1 on the cell right of the head.

usage: python3 joint.py STEPS      (e.g. 2000000; a few seconds per million steps)
"""
import sys
from cert import J


def table(text):
    t = {}
    for i, blk in enumerate(text.split("_")):
        for r in (0, 1):
            c = blk[3 * r:3 * r + 3]
            t[(i, r)] = None if c[0] == "-" else (int(c[0]), 1 if c[1] == "R" else -1, ord(c[2]) - 65)
    return t


X = table("1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD")
Y = table("1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---")
STX = [0, 1, 2, 3, 4, 5, 5, 3]          # J state -> X state (A..F = 0..5)
STY = [5, 0, 1, 2, 3, 4, 2, 0]          # J state -> Y state


class TMRun:
    def __init__(self, t, s):
        self.t, self.s, self.p, self.tape, self.n = t, s, 0, {}, 0

    def step(self):
        u = self.t[(self.s, self.tape.get(self.p, 0))]
        if u is None:
            return False
        self.tape[self.p] = u[0]
        self.p += u[1]
        self.s = u[2]
        self.n += 1
        return True


def main(N):
    x, y = TMRun(X, 0), TMRun(Y, 0)
    x.p = -1
    x.step()                                        # J starts at X's step 1
    jt, jp, js = {-1: 2}, 0, 1
    for n in range(N + 1):
        # compare
        assert x.s == STX[js] and x.p == jp, ("X", n)
        assert y.s == STY[js] and y.p == jp, ("Y", n)
        cells = set(jt) | set(x.tape) | set(y.tape) if n % 100000 == 0 else range(jp - 4, jp + 5)
        for i in cells:
            a = jt.get(i, 0)
            assert x.tape.get(i, 0) == (a != 0), ("X tape", n, i)
            want = 1 if (js == 7 and i == jp + 1) else int(a == 1)
            assert y.tape.get(i, 0) == want, ("Y tape", n, i)
        if n == N:
            break
        u = J.get((js, jt.get(jp, 0)))
        if u is None:
            assert (js, jt.get(jp, 0)) == (0, 1)
            assert not x.step() and not y.step()
            print("J stops after %d steps; X and Y halt" % n)
            return
        jt[jp] = u[0]
        jp += u[1]
        js = u[2]
        x.step()
        y.step()
        while y.s != STY[js] or y.p != jp:      # Y's detour: three steps for one of J
            y.step()
    print("ok: %d steps of J = %d of X = %d of Y, projections equal at every step" % (N, x.n, y.n))


if __name__ == "__main__":
    main(int(sys.argv[1]))
