"""A block simulator for 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---: the tape as words with exact repeat counts.

The tape on each side of the head is a list of entries (word, count), nearest the head last; counts are Python
integers of any size.  One move is either

  * a sweep: one of the 15 rules of `rules.py` (proved in `lean/Rules.lean`), which carries the head over a whole
    entry `(X)^n` and leaves `(Y)^n` behind it, whatever n is, or
  * a single step of the machine on the cell under the head.

After every move the cells nearest the head are folded back into entries (a copy of a word next to its own entry
joins it; two copies of a rule's word in a row become an entry), which never changes the tape.  So the cost of a run
is about the number of turns of the head, not the number of steps.  `Sim.expand()` gives the tape as a string for
comparison with a direct run (`--check`).

On top of this, `nestsim.py` jumps whole stretches of rounds at once.

usage: python3 blocksim.py MOVES            run from blank tape, print the tape in blocks at the end
       python3 blocksim.py --check STEPS    compare with a direct run at every turn up to STEPS steps
"""
import re
import sys

import rules

M = rules.M
TABLE = {}
for _q, _row in zip("ABCDEF", M.split("_")):
    for _c in "01":
        _t = _row[3 * int(_c):3 * int(_c) + 3]
        TABLE[_q, _c] = None if _t == "---" else (_t[0], _t[1], _t[2])


def direct(left, state, right, steps):
    """Plain run on strings (left in tape order, head on right[0]); returns (left, state, right, steps done)."""
    tape = dict(enumerate(left + right, -len(left)))
    pos, done = 0, 0
    while done < steps:
        t = TABLE[state, tape.get(pos, "0")]
        if t is None:
            break
        tape[pos] = t[0]
        pos += 1 if t[1] == "R" else -1
        state = t[2]
        done += 1
    lo, hi = min(tape, default=0), max(tape, default=0)
    lo, hi = min(lo, pos), max(hi, pos)
    s = "".join(tape.get(i, "0") for i in range(lo, hi + 1))
    return s[:pos - lo], state, s[pos - lo:], done


def verify(d, q, u, v, x):
    """A sweep with context, checked on its own cells only.  Leftwards (d = 'l'):  L (x)^n u q> v R  becomes
    L u q> v (y)^n R; rightwards (d = 'r'):  L u q> v (x)^n R  becomes  L (y)^n u q> v R.  One copy is run on
    the window x u v alone; if the head never leaves the window and comes back to `u q> v` with a word y where x
    was not, the rule holds for every n by induction.  Returns (y, steps per copy) or None."""
    cells = list(x + u + v) if d == "l" else list(u + v + x)
    pos = len(x) + len(u) if d == "l" else len(u)
    goal = len(u) if d == "l" else len(x) + len(u)
    state = q
    for k in range(1, 400):
        if not 0 <= pos < len(cells):
            return None
        t = TABLE[state, cells[pos]]
        if t is None:
            return None
        cells[pos] = t[0]
        pos += 1 if t[1] == "R" else -1
        state = t[2]
        if state == q and pos == goal:
            s = "".join(cells)
            if d == "l" and s[:len(u) + len(v)] == u + v:
                return s[len(u) + len(v):], k
            if d == "r" and s[len(x):] == u + v:
                return s[:len(x)], k
    return None


RULES = {}          # state -> list of (dir, v, u nearest the head first, x and y nearest first on their sides, steps)
FOLD_WORDS = {"L": set(), "R": set()}
RULE_TEXT = []
RULE_ARGS = []      # the arguments of add_rule for every rule, so that a saved run can learn its sweeps again


def add_rule(d, q, u, v, x):
    got = verify(d, q, u, v, x)
    if got is None:
        return False
    y, k = got
    if d == "l":
        entry = (d, v, u[::-1], x[::-1], y, k)
        FOLD_WORDS["L"].add(x[::-1])
        FOLD_WORDS["R"].add(y)
        text = f"L ({x})^n {u} {q}> {v} R -> L {u} {q}> {v} ({y})^n R"
    else:
        entry = (d, v, u[::-1], x, y[::-1], k)
        FOLD_WORDS["R"].add(x)
        FOLD_WORDS["L"].add(y[::-1])
        text = f"L {u} {q}> {v} ({x})^n R -> L ({y})^n {u} {q}> {v} R"
    if entry in RULES.get(q, []):
        return True
    RULES.setdefault(q, []).append(entry)
    RULE_ARGS.append((d, q, u, v, x))
    RULE_TEXT.append(" ".join(text.split()) + f"   [{k} steps a copy]")
    return True


def _load_rules():
    """The 15 rules of rules.py (lean/Rules.lean), each checked again by `verify`."""
    for name, a, b, _doc in rules.all_rules():
        m = re.fullmatch(r"L (\w)> (\w) \((\w+)\)\^n R", a)
        if m:
            q, h, x = m.groups()
            y = re.fullmatch(r"L \((\w+)\)\^n \w> \w R", b).group(1)
            d = "r"
        else:
            x, q, h = re.fullmatch(r"L \((\w+)\)\^n (\w)> (\w) R", a).groups()
            y = re.fullmatch(r"L \w> \w \((\w+)\)\^n R", b).group(1)
            d = "l"
        assert verify(d, q, "", h, x)[0] == y, name
        assert add_rule(d, q, "", h, x)


_load_rules()
N_PROVED = len(RULE_TEXT)
SPELL = 12  # how many cells near the head folding looks at


class Halt(Exception):
    pass


class Sim:
    def __init__(self, left="", state="A", right=""):
        self.L, self.R = [], []          # entries [word, count], nearest the head last
        self.state, self.steps, self.moves = state, 0, 0
        for c in left:
            self.push(self.L, c, "L")
        for c in reversed(right):
            self.push(self.R, c, "R")

    # --- cells -------------------------------------------------------------------------------------------------
    @staticmethod
    def pop(s):
        if not s:
            return "0"
        w, n = s[-1]
        if n == 1:
            s.pop()
        else:
            s[-1][1] = n - 1
        for c in reversed(w[1:]):
            s.append([c, 1])
        return w[0]

    def push(self, s, c, side):
        if not s and c == "0":
            return
        if s and s[-1][0] == c:
            s[-1][1] += 1
        else:
            s.append([c, 1])
        self.fold(s, side)

    @staticmethod
    def spell(s, limit=SPELL):
        """The cells nearest the head that are stored as single cells or single words: (string nearest first, number
        of entries)."""
        out, k, total = [], 0, 0
        for w, n in reversed(s):
            if total + len(w) * n > limit or (len(w) > 1 and n > 1):
                break
            out.append(w * n)
            total += len(w) * n
            k += 1
        return "".join(out), k

    def fold(self, s, side):
        while True:
            cells, k = self.spell(s)
            if k == len(s) or not cells:
                below = None
            else:
                below = s[-k - 1]
            # a copy of the word of the entry below, lying next to it, joins it
            if below is not None and len(below[0]) > 1 and len(cells) >= len(below[0]) and cells.endswith(below[0]):
                rest = cells[:-len(below[0])]
                del s[-k:]
                s[-1][1] += 1
                for c in reversed(rest):
                    if s[-1][0] == c:
                        s[-1][1] += 1
                    else:
                        s.append([c, 1])
                continue
            # two copies of a rule's word in a row become an entry
            done = False
            for w in FOLD_WORDS[side]:
                if len(w) > 1 and len(cells) >= 2 * len(w) and cells.endswith(w + w):
                    rest = cells[:-2 * len(w)]
                    del s[-k:]
                    s.append([w, 2])
                    for c in reversed(rest):
                        if s[-1][0] == c:
                            s[-1][1] += 1
                        else:
                            s.append([c, 1])
                    done = True
                    break
            if not done:
                return

    # --- entries -----------------------------------------------------------------------------------------------
    def take(self, s, x):
        """If the side starts (nearest first) with x^n for an entry of n copies, remove it and return n, else 0.
        A few cells in front of an entry of a rotation of x are re-bracketed: s (w)^n = (x)^n s."""
        if not s:
            return 0
        w, n = s[-1]
        if w == x:
            s.pop()
            return n
        if len(x) == 1:
            return 0
        cells, k = self.spell(s, len(x) - 1)
        if 0 < len(cells) < len(x) and k < len(s):
            w, n = s[-k - 1]
            if len(w) == len(x) and w.endswith(cells) and cells + w[:len(w) - len(cells)] == x:
                del s[-k - 1:]
                for c in reversed(cells):
                    if s and s[-1][0] == c:
                        s[-1][1] += 1
                    else:
                        s.append([c, 1])
                return n
        return 0

    def put(self, s, w, n, side):
        if s and s[-1][0] == w:
            s[-1][1] += n
        else:
            s.append([w, n])

    # --- moves -------------------------------------------------------------------------------------------------
    def move(self):
        """One sweep or one step.  Returns 'sweep' or 'step'; raises Halt."""
        q = self.state
        self.moves += 1
        for d, v, u, x, y, k in RULES.get(q, ()):
            got_v = self.cells(self.R, len(v))
            if got_v == v:
                got_u = self.cells(self.L, len(u))
                if got_u == u:
                    n = self.take(self.R if d == "r" else self.L, x)
                    if n:
                        if d == "r":
                            self.put(self.L, y, n, "L")
                        else:
                            self.put(self.R, y, n, "R")
                        for c in reversed(u):
                            self.push(self.L, c, "L")
                        for c in reversed(v):
                            self.push(self.R, c, "R")
                        self.steps += n * k
                        self.last_n = n
                        return "sweep"
                for c in reversed(got_u):
                    self.push(self.L, c, "L")
            for c in reversed(got_v):
                self.push(self.R, c, "R")
        c = self.pop(self.R)
        t = TABLE[q, c]
        if t is None:
            self.push(self.R, c, "R")
            raise Halt
        self.steps += 1
        self.state = t[2]
        if t[1] == "R":
            self.push(self.L, t[0], "L")
        else:
            self.push(self.R, t[0], "R")
            self.push(self.R, self.pop(self.L), "R")
        return "step"

    def cells(self, s, k):
        return "".join(self.pop(s) for _ in range(k))

    def window(self, k=24):
        """k cells on each side of the head, without changing the tape: (left in tape order, right)."""
        L = [e[:] for e in self.L[-k:]]
        R = [e[:] for e in self.R[-k:]]
        return self.cells(L, k)[::-1], self.cells(R, k)

    def learn(self, look=200):
        """Look for a sweep that is being walked one word at a time: run up to `look` moves, and if the cells around
        the head come back shifted by one word, try to make a rule of it (`verify`).  Returns the rule text or None.
        The run itself is not changed by this (the moves made are ordinary moves)."""
        q0 = self.state
        l0, r0 = self.window()
        for _ in range(look):
            self.move()
            if self.state != q0:
                continue
            l1, r1 = self.window()
            for w in (1, 2, 3, 4, 6, 8):
                if l1[w:] == l0[:-w]:                                    # head went w cells left
                    for nu in range(0, 9):
                        for nv in range(1, 9):
                            u, v = l0[len(l0) - nu:], r0[:nv]
                            x = l0[len(l0) - nu - w:len(l0) - nu]
                            n0 = len(RULE_TEXT)
                            if add_rule("l", q0, u, v, x) and len(RULE_TEXT) > n0:
                                return RULE_TEXT[-1]
                if r1[8:len(r1) - w] == r0[8 + w:]:                      # head went w cells right
                    for nu in range(0, 9):
                        for nv in range(1, 9):
                            u, v = l0[len(l0) - nu:], r0[:nv]
                            x = r0[nv:nv + w]
                            n0 = len(RULE_TEXT)
                            if add_rule("r", q0, u, v, x) and len(RULE_TEXT) > n0:
                                return RULE_TEXT[-1]
        return None

    # --- output ------------------------------------------------------------------------------------------------
    def expand(self):
        left = "".join((w * n)[::-1] for w, n in self.L)
        right = "".join(w * n for w, n in reversed(self.R))
        return left, self.state, right

    def show(self, big=3):
        def side(s, rev):
            out = []
            for w, n in (s if rev else reversed(s)):
                w2 = w[::-1] if rev else w
                out.append(w2 * n if len(w) * n <= big * 4 and len(w) == 1 or n == 1 else f"({w2})^{n}")
            return " ".join(out)
        return f"{side(self.L, True)} {self.state}> {side(self.R, False)}"


def check(steps):
    s = Sim()
    tape = ("", "A", "")
    at = 0
    n = 0
    while s.steps < steps:
        s.move()
        tape = direct(tape[0], tape[1], tape[2], s.steps - at)[:3]
        at = s.steps
        l, q, r = s.expand()
        if (l.lstrip("0"), q, r.rstrip("0")) != (tape[0].lstrip("0"), tape[1], tape[2].rstrip("0")):
            print("MISMATCH at step", s.steps)
            print(l.lstrip("0"), q, r.rstrip("0"))
            print(tape[0].lstrip("0"), tape[1], tape[2].rstrip("0"))
            return 1
        n += 1
    print(f"ok: {n} moves, {s.steps} steps, tape equal to the direct run after every move")
    return 0


def main():
    if sys.argv[1] == "--check":
        return check(int(float(sys.argv[2])))
    s = Sim()
    try:
        for _ in range(int(float(sys.argv[1]))):
            s.move()
    except Halt:
        print("HALT")
    print(f"moves {s.moves} steps {s.steps}")
    print(s.show())
    return 0


if __name__ == "__main__":
    sys.exit(main())
