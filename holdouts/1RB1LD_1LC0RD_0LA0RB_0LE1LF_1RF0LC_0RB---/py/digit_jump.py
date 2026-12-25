"""1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---: a simulator that jumps with the digit rule of lean/Digits.lean.

DeepMind's stack reduction (pages/.../stack-reduction.js) is the exact slow form.  Its token loop is almost all of the
run.  Here the loop is cut into digits: right of the head `1010`, `1000` (base 2) and `101` (base 3); left of the head
the same digits after the head has passed.  Until the head leaves this clean stretch, the number of crossings at each
digit follows from its neighbour (halved or tripled), so the whole stretch is done in one jump, step count included.
Anything else (a defect next to the head, the end of the tape) is done rule by rule.

usage: python3 digit_jump.py check [STEPS]    compare tape, state and step count with the plain machine (default 3000000)
       python3 digit_jump.py run SECONDS      run from blank tape, print progress, events and how close halts came
"""
import collections
import math
import sys
import time

M = "1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---"
Z = -1        # token: the cell 0.  A token a >= 0 is 1^(a+1) 0, read outward from the head.
BUMP = None   # in a list of pushes: one more 1 in front of the block below


def loop_D(u):
    """One rule of the token loop in mode D on tokens u: (mode, tokens, pushes top first, steps)."""
    a, u = u[-1], u[:-1]
    if a == Z:
        if not u:
            return "exit", [], [], 2
        return "B", u[:-1] + [0 if u[-1] == Z else u[-1] + 1], [], 3
    if a == 0:
        b, u = u[-1], u[:-1]
        if b == Z:
            return "D", u, [(0, 0), BUMP], 13
        if b == 0:
            return "D", u, [(0, 2)], 4
        if b > 1:
            return "HALT", u, [], 5
        two = [(0, 0), (0, 0)]
        if not u:
            return "exit", [], two, 18
        return "B", u[:-1] + [0 if u[-1] == Z else u[-1] + 1], two, 19
    if a == 1:
        return "B", u + [Z, 0], [], 15
    if a == 2:
        return "D", u, [(0, 0), (0, 0)], 6
    if a == 3:
        return "B", u + [Z, 0, 0], [], 19
    return "HALT", u, [], 7


class Run:
    """L, R: DeepMind's stacks (top last), R entries (d, g) = 1^(d+1) 0^(g+1).  U: tokens of the loop (top last)."""

    def __init__(self):
        self.m, self.L, self.R, self.t = "DB", [], [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0)], 51
        self.count = collections.Counter()
        self.close = []      # (steps, need) each time the cells 0111 are made; a halt there would take need = 1

    def bump_l(self):
        if self.L:
            self.L[-1] += 1
        else:
            self.L.append(0)

    def push(self, w):
        for x in reversed(w):
            if x is not BUMP:
                self.R.append(x)
            elif self.R:
                self.R[-1] = (self.R[-1][0] + 1, self.R[-1][1])
            else:
                self.R.append((0, 0))

    # ---- the clean stretch around the head
    def digits_right(self):
        """Digits 0, 1, 'T' right of the head; index and eaten 1s of the first block after them."""
        R, i, eaten, out = self.R, len(self.R) - 1, 0, []
        while i >= 0:
            d, g = R[i][0] - eaten, R[i][1]
            if d > 0 or g == 1:
                break
            if g == 2:
                out.append(1)
                i, eaten = i - 1, 0
            elif i == 0:
                break
            elif R[i - 1][0] > 0:
                out.append("T")
                i, eaten = i - 1, 1
            elif R[i - 1][1] == 0 and not (i >= 2 and R[i - 2][0] > 0):
                out.append(0)
                i, eaten = i - 2, 0
            else:
                break
        return out, i, eaten

    def digits_left(self):
        """Passed digits left of the head, nearest first: 0 for a binary one, 1..3 for a T in that state."""
        U, j, out = self.U, len(self.U), []
        while j:
            a, b = U[j - 1], U[j - 2] if j > 1 else None
            if a == 1:
                out.append(2)
                j -= 1
            elif (a, b) in ((0, 0), (Z, 0), (0, Z)):
                out.append({(0, 0): 0, (Z, 0): 1, (0, Z): 3}[a, b])
                j -= 2
            else:
                break
        return out, j

    def need(self):
        """need of lean/Digits.lean for everything right of the head (None if it is not a clean word)."""
        w, i, _ = self.digits_right()
        if i >= 0:
            return None
        n = 1
        for y in reversed(w):
            n = (n + 2) // 3 if y == "T" else 2 * n - 1 + y
        return n

    # steps a T has used since it was at rest, after k outward passes in the current round
    SINCE = {1: 0, 2: 3, 3: 18}
    TOKENS = {0: (0, 0), 1: (0, Z), 2: (1,), 3: (Z, 0)}

    def jump(self):
        """Mode B: go on until the head leaves the clean stretch.  False if there is no digit to the right."""
        right, i, eaten = self.digits_right()
        if not right:
            return False
        left, j = self.digits_left()
        # Suppose the head leaves at the left: arrivals from the left at each digit, left to right.
        x, arr = 0, []
        for s in reversed(left):
            arr.append(x)
            x = x // 2 if s == 0 else 3 * x + 3 - s
        x += 1
        for y in right:
            arr.append(x)
            x = 3 * x if y == "T" else (x + 1 - y) // 2
        t, since, tok = 0, self.SINCE, self.TOKENS
        if x == 0:
            out = []
            for k, n in enumerate(arr):
                s = left[len(left) - 1 - k] if k < len(left) else None
                if s:                                      # a passed T: finish its round, then n whole rounds
                    out.append("T")
                    t += 38 * n + 31 - since[s]
                elif s is None and right[k - len(left)] == "T":
                    out.append("T")
                    t += 38 * n
                else:
                    y = 1 if s == 0 else right[k - len(left)]
                    p = (n + 1 - y) // 2
                    out.append(y ^ (n & 1))
                    t += 12 * p + 7 * (n - p) + (4 if s == 0 else 0)
            self.cut(i, eaten)
            for y in reversed(out):
                self.push([(0, 0), BUMP] if y == "T" else [(0, 2)] if y else [(0, 0), (0, 0)])
            del self.U[j:]
            self.t += t
            self.lm = "D"
            return True
        # The head gets through on the right first: passes needed at each digit, right to left.
        o, new = 1, []
        for y in reversed(right):
            if y == "T":
                a = (o + 2) // 3
                s = o - 3 * (a - 1)
                t += 38 * a - 31 + since[s]
            else:
                a, s = 2 * o - 1 + y, 0
                t += 12 * o - 4 + 7 * (a - o)
            new.append(s)
            o = a
        o -= 1
        passed = []
        for s in left:
            if s == 0:
                a = 2 * o
                t += 19 * o
            else:
                a = max(0, (o - 3 + s + 2) // 3)
                k = s + o - 3 * a
                t += 38 * a + since[k] - since[s]
                s = k
            passed.append(s)
            o = a
        assert o == 0
        self.cut(i, eaten)
        del self.U[j:]
        for s in reversed(passed):
            self.U += tok[s]
        for s in reversed(new):
            self.U += tok[s]
        self.t += t
        return True

    def cut(self, i, eaten):
        del self.R[i + 1:]
        if eaten:
            self.R[i] = (self.R[i][0] - 1, self.R[i][1])

    # ---- the token loop
    def loop(self):
        self.U, self.lm = [Z], "B"
        R = self.R
        while True:
            U = self.U
            if self.lm == "B":
                if R and self.jump():
                    pass
                elif not R:
                    self.count["right end"] += 1
                    a = U.pop()
                    if a == Z:
                        U.append(a)
                    if a > 1:
                        self.lm = "HALT"
                    else:
                        self.push([(0, 0), (1, 0), (0, 0)] if a == 1 else [(0, 0), (0, 0)])
                        self.lm = "D"
                    self.t += {Z: 15, 0: 3, 1: 32}.get(a, 4)
                else:
                    d, g = R.pop()
                    if d:
                        R.append((d - 1, g))
                        U.append(Z)
                        self.t += 3
                    elif g == 0:
                        U.append(0)
                        self.t += 4
                    else:
                        self.push([(0, 0), BUMP] if g == 1 else [(0, 0), (0, 0)])
                        self.lm = "D"
                        self.t += 7
            else:
                if U[-1] == Z and len(U) > 1 and U[-2] == 1:
                    self.close.append((self.t, self.need()))
                if len(U) > 1 and U[-1] == 0 and U[-2] == 1:
                    self.count["h at a T in state 2"] += 1
                self.lm, u, w, dt = loop_D(U[-4:])
                self.U = U[:-4] + u if self.lm != "exit" else []
                self.push(w)
                self.t += dt
            if self.lm == "HALT":
                self.m = "HALT"
                return
            if self.lm == "exit":
                self.bump_l()
                self.m = "FB"
                return
            if Z not in self.U:
                self.L += self.U
                self.m = "BR" if self.lm == "B" else "DB"
                return

    # ---- the outer modes
    def step(self):
        L, R, m = self.L, self.R, self.m
        if not L or (m == "DB" and L == [0]):
            self.count["left end"] += m != "DB" or L == [0]
        if m == "FB":
            self.m = "BR"
            self.t += 1
        elif m == "CL":
            if not L:
                L.append(0)
                self.push([BUMP])
                self.t += 3
            elif L[-1] == 0:
                L.pop()
                self.t += 1
                self.loop()
            else:
                L[-1] -= 1
                self.m = "BR"
                self.t += 1
        elif m == "DB":
            if not L:
                L.append(0)
                self.m = "FB"
                self.t += 2
                return
            a = L.pop()
            if a == 0 and not L:
                L.append(0)
                R.append((0, 1))
                self.m = "CL"
                self.t += 5
            elif a == 0:
                b = L.pop()
                R.append((0, 2))
                self.t += 4
                if b:
                    L.append(b - 1)
                    self.m = "DL"
            elif a == 1:
                self.bump_l()
                R.append((1, 0))
                self.m = "CL"
                self.t += 7
            else:
                self.push([(0, 0), (0, 0)])
                self.t += 6
                if a > 2:
                    L.append(a - 3)
                    self.m = "DL"
        elif m == "DL":
            if not L:
                L.append(0)
                self.m = "FB"
                self.t += 2
            elif L[-1] == 0:
                L.pop()
                self.push([BUMP])
                self.m = "FB"
                self.t += 1
            else:
                self.m = "HALT"
        elif not R:
            if not L:
                L.append(0)
                R.append((1, 0))
                self.m = "CL"
                self.t += 4
                return
            a = L.pop()
            self.push([(0, 0), (0, 0)])
            self.t += 3
            self.m = "DB"
            if a:
                L.append(a - 1)
                self.m = "DL"
        else:
            d, g = R.pop()
            if d:
                R.append((d - 1, g))
                self.t += 3
                self.loop()
            elif g == 0:
                L.append(0)
                self.m = "FB"
                self.t += 3
            else:
                self.push([(0, 0), BUMP] if g == 1 else [(0, 0), (0, 0)])
                self.m = "DB"
                self.t += 7

    def raw(self):
        """(state, head symbol, left cells outward, right cells outward), without trailing blanks."""
        left = "".join("1" * (a + 1) + "0" for a in reversed(self.L))
        right = "".join("1" * (d + 1) + "0" * (g + 1) for d, g in reversed(self.R))
        head = "0"
        if self.m in ("CL", "DL"):
            head, left = (left or "0")[0], left[1:]
        elif self.m == "BR":
            head, right, left = (right or "0")[0], right[1:], "0" + left
        return self.m[0], head, left.rstrip("0"), right.rstrip("0")


def check(limit):
    T = {(s, b): (row[3 * b], row[3 * b + 1], row[3 * b + 2]) for s, row in zip("ABCDEF", M.split("_")) for b in (0, 1)}
    tape, h, q, t = collections.defaultdict(lambda: "0"), 0, "A", 0
    run, n = Run(), 0
    while run.t <= limit:
        while t < run.t:
            w, d, q = T[q, int(tape[h])]
            tape[h] = w
            h += 1 if d == "R" else -1
            t += 1
        lo, hi = min(tape), max(tape)
        got = (q, tape[h], "".join(tape[i] for i in range(h - 1, lo - 1, -1)).rstrip("0"),
               "".join(tape[i] for i in range(h + 1, hi + 1)).rstrip("0"))
        assert got == run.raw(), (n, t, got, run.raw())
        n += 1
        run.step()
    print(f"{n} configurations up to step {t:,}: tape, head, state and step count agree with the plain machine")


def main(seconds):
    run, n, nxt, t0 = Run(), 0, 1000, time.time()
    while run.m != "HALT" and time.time() - t0 < seconds:
        run.step()
        n += 1
        if n == nxt or run.m == "HALT":
            print(f"{n:>9} outer moves, {run.m}, 10^{math.log10(run.t):.1f} steps, "
                  f"{sum(a + 2 for a in run.L) + sum(d + g + 2 for d, g in run.R)} cells", flush=True)
            nxt = int(nxt * 1.7)
    print(f"stopped after {n} outer moves at 10^{math.log10(run.t):.1f} steps, mode {run.m}")
    print(dict(run.count), "cells 0111 made:", len(run.close))
    print("bits of need / bits of the step count when 0111 is made (a halt there takes need = 1):")
    print("  " + " ".join(f"{math.log2(k):.0f}/{math.log2(t):.0f}" if k else "?" for t, k in run.close))
    late = [math.log2(k) / math.log2(t) for t, k in run.close if k and t > 10**9]
    if late:
        print(f"smallest ratio after 10^9 steps: {min(late):.2f}")


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "check":
        check(int(sys.argv[2]) if len(sys.argv) > 2 else 3000000)
    elif len(sys.argv) == 3 and sys.argv[1] == "run":
        main(float(sys.argv[2]))
    else:
        sys.exit(__doc__)
