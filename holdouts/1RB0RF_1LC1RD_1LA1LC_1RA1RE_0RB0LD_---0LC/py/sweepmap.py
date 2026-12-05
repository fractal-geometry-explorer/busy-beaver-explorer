"""The exact sweep map of the list-code machines, and an exact simulator built on it.

Three holdouts share the map (lean/Sweep.lean in each folder proves it):

  1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC   (table T1)
  1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC   (table T3)
  1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD   (table T3 with its states renamed, started in another state)

Tape left of the head, read left to right: blocks 1^(3k+2) 0 (the list k_1 .. k_n), then a tail 1^(3j+1).
A round trip starts in the round-trip state (D, or A for the renamed table) on a gap of at least three 0s just right
of the tail, and ends in the same state three cells further right, after a tail 1.  With lists written left to
right (last element nearest the head):

  W(Q + [x, 0], j)   = Q + [x+2] + [0]*j                                  23 + 8j steps (T1), 21 + 6j (T3)
  W(Q + [x, m], j)   = S_(m-1) + [1] + [0]*j,  S_0 = W(Q, x+1),  S_(i+1) = W(S_i, 0)
                                                    inner steps + 23 + 9m + 8j (T1), + 21 + 9m + 6j (T3)

The recursion is undefined (raises Left) when it needs an element left of the list: that is a round trip that
reaches the left end of the tape, where the map is not decoded yet.

usage:
  python3 sweepmap.py test MACHINE [N]          # W against direct simulation on N random lists
  python3 sweepmap.py run MACHINE STEPS          # exact run from blank tape: map jumps + plain steps at the left end
  python3 sweepmap.py validate MACHINE STEPS     # the same run, then the whole tape compared with a plain simulation
"""
import random
import sys

sys.setrecursionlimit(1_000_000)

MACHINES = {
    "1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC": dict(rt="D", cost=(23, 8, 9)),
    "1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC": dict(rt="D", cost=(21, 6, 9)),
    "1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD": dict(rt="A", cost=(21, 6, 9)),
}


def parse(text):
    t = {}
    for i, grp in enumerate(text.split("_")):
        for r in range(2):
            s = grp[3 * r:3 * r + 3]
            t[(chr(65 + i), r)] = None if s[0] == "-" else (int(s[0]), 1 if s[1] == "R" else -1, s[2])
    return t


class Left(Exception):
    """The recursion needs the left end of the tape."""


def W(L, j, cost=(23, 8, 9)):
    """The map on a list (left to right) and a tail j; returns (new list, steps). The new tail is always 0."""
    c0, cj, cm = cost
    if len(L) < 2:
        raise Left
    Q, x, m = L[:-2], L[-2], L[-1]
    if m == 0:
        return Q + [x + 2] + [0] * j, c0 + cj * j
    R, n = W(Q, x + 1, cost)
    for _ in range(m - 1):
        R, k = W(R, 0, cost)
        n += k
    return R + [1] + [0] * j, n + c0 + cm * m + cj * j


def cells(L, j):
    out = []
    for k in L:
        out += [1] * (3 * k + 2) + [0]
    return out + [1] * (3 * j + 1)


def round_trip_sim(T, rt, L, j, maxsteps=10 ** 7):
    """Direct simulation of one round trip from blank-left tape; (list, tail, steps) or 'left'/'halt'."""
    t = {i: c for i, c in enumerate(cells(L, j))}
    p = len(t)
    start, st, n = p, rt, 0
    while True:
        tr = T[(st, t.get(p, 0))]
        if tr is None:
            return "halt"
        w, d, st = tr
        t[p] = w
        p += d
        n += 1
        if p < 0 or n > maxsteps:
            return "left"
        if st == rt and p == start + 3:
            break
    s = "".join(str(t.get(i, 0)) for i in range(0, p))
    parts = s.split("0")
    if parts[0] == "" or any(len(b) % 3 != 2 for b in parts[:-1]) or len(parts[-1]) % 3 != 1:
        return "left"
    return [(len(b) - 2) // 3 for b in parts[:-1]], (len(parts[-1]) - 1) // 3, n


def test(machine, N=2000, seed=1):
    T, spec = parse(machine), MACHINES[machine]
    rnd = random.Random(seed)
    ok = left = 0
    for _ in range(N):
        L = [rnd.choice([0, 0, 0, 1, 1, 2, 3, 4]) for _ in range(rnd.randint(2, 12))]
        j = rnd.choice([0, 0, 1, 2, 3])
        sim = round_trip_sim(T, spec["rt"], L, j)
        try:
            mine = W(L, j, spec["cost"])
        except Left:
            mine = "left"
        if sim == "left" and mine == "left":
            left += 1
            continue
        assert sim != "halt", (L, j)
        assert sim != "left" and mine != "left", (L, j, sim, mine)
        assert (sim[0], sim[1], sim[2]) == (mine[0], 0, mine[1]), (L, j, sim, mine)
        ok += 1
    print(f"{machine}: {ok} round trips equal to the map (list, tail and step count), {left} reach the left end "
          f"in both; no mismatch")


class _Base(Exception):
    pass


class Engine:
    """Exact simulator: a bytearray tape; every round trip whose recursion stays in the bulk is one jump."""

    def __init__(self, machine, size=1 << 24):
        self.T, spec = parse(machine), MACHINES[machine]
        self.rt = spec["rt"]
        self.c0, self.cj, self.cm = spec["cost"]
        self.tape = bytearray(size)
        self.p = self.lo = self.hi = size // 2
        self.st, self.steps, self.jumps, self.plain = "A", 0, 0, 0

    def _pop(self):
        if self.stack:
            return self.stack.pop()
        t, q, n = self.tape, self.ptr - 1, 0
        while t[q] == 1:
            q -= 1
            n += 1
        if n % 3 != 2:
            raise _Base
        self.ptr = q
        return (n - 2) // 3

    def _W(self, j):
        m = self._pop()
        x = self._pop()
        if m == 0:
            self.stack.append(x + 2)
            self.stack.extend([0] * j)
            return self.c0 + self.cj * j
        n = self._W(x + 1)
        for _ in range(m - 1):
            n += self._W(0)
        self.stack.append(1)
        self.stack.extend([0] * j)
        return n + self.c0 + self.cm * m + self.cj * j

    def _jump(self):
        t, p = self.tape, self.p
        if t[p] or t[p + 1] or t[p + 2]:
            return False
        q, n = p - 1, 0
        while t[q] == 1:
            q -= 1
            n += 1
        if n % 3 != 1:
            return False
        self.ptr, self.stack = q, []
        try:
            c = self._W((n - 1) // 3)
        except _Base:
            return False
        pos = self.ptr + 1
        for k in self.stack:
            w = 3 * k + 2
            t[pos:pos + w] = b"\x01" * w
            t[pos + w] = 0
            pos += w + 1
        t[pos] = 1
        assert pos + 1 == p + 3
        self.p = p + 3
        self.hi = max(self.hi, self.p)
        self.steps += c
        self.jumps += 1
        return True

    def run(self, maxsteps):
        T, t = self.T, self.tape
        while self.steps < maxsteps:
            if self.st == self.rt and t[self.p] == 0 and self._jump():
                continue
            tr = T[(self.st, t[self.p])]
            if tr is None:
                return "halt"
            w, d, self.st = tr
            t[self.p] = w
            self.p += d
            self.steps += 1
            self.plain += 1
            if self.p < self.lo:
                self.lo = self.p
            if self.p > self.hi:
                self.hi = self.p
        return None


def validate(machine, N):
    e = Engine(machine)
    r = e.run(N)
    T = parse(machine)
    t, p, st = {}, 0, "A"
    for _ in range(e.steps):
        tr = T[(st, t.get(p, 0))]
        w, d, st = tr
        t[p] = w
        p += d
    off = len(e.tape) // 2
    mine = {i - off: v for i, v in enumerate(e.tape) if v}
    ref = {i: v for i, v in t.items() if v}
    same = mine == ref and p == e.p - off and st == e.st
    print(f"{machine}: {e.steps} steps ({e.jumps} round trips jumped, {e.plain} plain steps); "
          f"{'same tape, head and state as plain simulation' if same else 'MISMATCH'}")
    return same


if __name__ == "__main__":
    cmd, machine = sys.argv[1], sys.argv[2]
    if cmd == "test":
        test(machine, int(sys.argv[3]) if len(sys.argv) > 3 else 2000)
    elif cmd == "run":
        e = Engine(machine)
        r = e.run(float(sys.argv[3]))
        print(r or "running", e.steps, "steps;", e.jumps, "round trips jumped;", e.plain, "plain steps;",
              "tape", e.lo - len(e.tape) // 2, "..", e.hi - len(e.tape) // 2)
    elif cmd == "validate":
        sys.exit(0 if validate(machine, float(sys.argv[3])) else 1)
