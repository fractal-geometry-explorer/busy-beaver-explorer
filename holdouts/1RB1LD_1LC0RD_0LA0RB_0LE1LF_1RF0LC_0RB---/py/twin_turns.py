"""Do 1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB--- and 1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB always turn at the
same places?  Works on plain tapes for either machine: a stretch of clean digits around the head (lean/Digits.lean) is
done in one jump, every other step is a step of the machine.  A turn is the head reaching a new cell at an end of the tape
after the last new cell was at the other end.

usage: python3 twin_turns.py check            each machine: every jump lands on a configuration of the plain run
       python3 twin_turns.py compare SECONDS  turns of both machines, side by side, until they differ; then the turn law

The turn law (measured).  Let b and T be the numbers of base-2 and base-3 digits on the tape and W = R0 * 2^b / 3^T.  The tape next
grows on the right if W < W*, on the left if W > W*, for one constant W*.  A move of the left end adds one T, a move of the right end
turns two T into two base-2 digits, so W is divided by 3 or multiplied by 36.
"""
import math
import sys
import time

THIS, TWIN = "1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---", "1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB"
PASSED = ("1010", "010", "110", "100")          # b, T1, T2, T3, read outward from the head


class Run:
    def __init__(self, machine):
        self.T = {(s, b): (r[3 * b], r[3 * b + 1], r[3 * b + 2])
                  for s, r in zip("ABCDEF", machine.split("_")) for b in (0, 1) if r[3 * b] != "-"}
        self.go, self.back = ("B", "D") if machine == THIS else ("C", "F")
        self.q, self.l, self.r = "A", [], []     # cells, nearest last; head on r's last cell; blanks are not stored
        self.pos = self.lo = self.hi = 0
        self.side, self.turns, self.halted = "", [], False
        self.jumps = self.steps = 0

    def step(self):
        l, r = self.l, self.r
        c = r.pop() if r else "0"
        t = self.T.get((self.q, int(c)))
        if t is None:
            r.append(c)
            self.halted = True
            return
        self.steps += 1
        if t[1] == "R":
            l.append(t[0])
            self.pos += 1
        else:
            r.append(t[0])
            r.append(l.pop() if l else "0")
            self.pos -= 1
        self.q = t[2]
        side = "L" if self.pos < self.lo else "R" if self.pos > self.hi else ""
        if side:
            self.lo, self.hi = min(self.lo, self.pos), max(self.hi, self.pos)
            if side != self.side:
                self.turns.append((side, -self.lo, self.hi))
                self.side = side

    def jump(self):
        l, r = self.l, self.r
        if self.q != self.go or not l or l[-1] != "0":
            return False
        s, i, right = r, len(r), []
        while i >= 4:
            w = "".join(reversed(s[i - 4:i]))
            if w == "1011":
                right.append(2)
                i -= 3
            elif w in ("1010", "1000"):
                right.append(int(w == "1000"))
                i -= 4
            else:
                break
        if not right:
            return False
        j, left = len(l) - 1, []
        while j >= 3:
            w = "".join(reversed(l[max(0, j - 4):j]))
            k = next((k for k, p in enumerate(PASSED) if w.startswith(p)), None)
            if k is None:
                break
            left.append(k)
            j -= len(PASSED[k])
        x, arr = 0, []
        for s in reversed(left):
            arr.append((s, x))
            x = 3 * x + 3 - s if s else x // 2
        x += 1
        for y in right:
            arr.append((y, x))
            x = 3 * x if y == 2 else (x + 1 - y) // 2
        n = len(left)
        if x == 0:                               # back on the left
            out = ["101" if (s if k < n else s == 2) else ("1000" if (1 if k < n else s) ^ (a & 1) else "1010")
                   for k, (s, a) in enumerate(arr)]
            del r[i:]
            r += reversed("".join(out))
            r.append("0")
            self.pos -= len(l) - j
            del l[j:]
            self.q = self.back
        else:                                    # through on the right
            o, new = 1, []
            for y in reversed(right):
                if y == 2:
                    a = (o + 2) // 3
                    new.append(o - 3 * (a - 1))
                else:
                    a = 2 * o - 1 + y
                    new.append(0)
                o = a
            o -= 1
            passed = []
            for s in left:
                a = max(0, (o - 1 + s) // 3) if s else 2 * o
                passed.append(s + o - 3 * a if s else 0)
                o = a
            assert o == 0
            self.pos += len(r) - i
            del r[i:]
            del l[j:]
            for k in list(reversed(passed)) + list(reversed(new)):
                l += reversed(PASSED[k])
            l.append("0")
        self.jumps += 1
        return True

    def move(self):
        if not self.jump():
            self.step()

    def cells(self):
        return self.q, self.pos, "".join(self.l).lstrip("0"), "".join(self.r).lstrip("0")


def check(machine, limit=3 * 10**6):
    a, b = Run(machine), Run(machine)
    b.jump = lambda: False
    n = 0
    while b.steps < limit:
        a.move()
        goal = a.cells()
        while True:
            b.step()
            if (b.q, b.pos) == goal[:2] and b.cells() == goal:
                break
            if b.steps > limit:
                break
        n += 1
    k = len(b.turns)
    assert a.turns[:k - 1] == b.turns[:k - 1]
    print(f"{machine}: {n} moves ({a.jumps} jumps) follow the plain run for {limit:,} steps, {k} turns")


def compare(seconds):
    a, b, end, seen = Run(THIS), Run(TWIN), time.time() + seconds, 0
    while time.time() < end:
        for r in (a, b):
            while len(r.turns) <= seen and not r.halted:
                r.move()
            if r.halted:
                print("HALT", r.cells())
                return
        x, y = a.turns[seen], b.turns[seen]
        if seen >= 2 and (x[0] != y[0] or x[1] + 1 != y[1] or x[2] - 1 != y[2]):
            print(f"turn {seen + 1} differs: {x} and {y}; turns before: {a.turns[max(0, seen - 4):seen]}")
            return
        seen += 1
    law(a.turns[40:seen])
    print(f"{seen} turns agree (extents shifted by one cell), last {a.turns[seen - 1]} and {b.turns[seen - 1]}")


R0 = 1201 / 2240            # limit of the digits' value times 3^T / 2^b


def law(turns):
    """Bounds on W* from the turns of THIS: W just before each right turn, and one left move earlier."""
    w = []
    for side, lo, hi in turns:
        if side == "R":
            b = hi - 14
            assert (lo + 13) % 3 == 0
            w.append(math.exp(math.log(R0) + b * math.log(2) - ((lo + 13) // 3 - b) * math.log(3)))
    ok = max(w) < 3 * min(w)
    print(f"turn law over {len(w)} right turns: {'holds' if ok else 'FAILS'}, {max(w):.7f} < W* < {3 * min(w):.7f}")


if __name__ == "__main__":
    if sys.argv[1:] == ["check"]:
        check(THIS)
        check(TWIN)
    elif len(sys.argv) == 3 and sys.argv[1] == "compare":
        compare(float(sys.argv[2]))
    else:
        sys.exit(__doc__)
