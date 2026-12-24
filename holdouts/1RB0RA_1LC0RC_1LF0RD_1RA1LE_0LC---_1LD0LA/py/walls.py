"""Wall-and-defect simulator of 1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA (trusted computation).

The tape during a sweep is   left region | head | right region:
  left region   runs (100)^n separated by left defects   (generic ones: `0`, `10`, `000`),
  right region  runs (011)^n separated by right defects  (the separators `1`, `01`, `111`),
and the head is a wall between the two.  Two exact shortcuts move the wall across a long run:
  R   D> (011)^n  ->  (100)^n X>      X = D for even n, A for odd n (the same from A>)          3n steps
  L   (100)^n <D on a 1  ->  <D on a 1, then 1 0 (110)^(n-1) and the old head cell               7n steps
        (the wave D,E,C,F,A,B,C reads only the block it is in and the last cell of the block before)
Everything else (the wall within 3 blocks of a defect or of a tape end) is run cell by cell on a window that
reaches 3 blocks into the next run of 6 or more on each side, and the result is remembered.  So a run of 6 or
more blocks enters the computation only through its parity; shorter runs are exact data of a window.

usage:
  walls.py check [SNAPS]     compare with the output of c/leftsnaps.c (stdin or file): tape and step of every sweep
  walls.py run N             N sweeps from blank tape: steps, right-end visits, tape
  walls.py rules             the nine one-defect interactions, by direct run
  walls.py cycle J T0 P      the tape cut after the block that follows separator J, started from sweep T0 of
                             the real run with the long blocks replaced by 10^9 (same parity): is it periodic
                             with period P sweeps, how do the long blocks change, when does the wall leave?
  walls.py periods N         periods of the first J separators over N sweeps, and where they slip
  walls.py halts [NL NR G]   every window with up to NL left and NR right defects and gaps 0..G: which halt
  walls.py tape N TOKENS...  N sweeps from the given tape (block lengths and separators in turn, head in D on
                             the first cell), e.g.  tape 60 2 01 5 1 3 111 6 1 3 1 1 01 6 1 2 1 2   (halts)
  walls.py random SEED RUNS SWEEPS   random starting tapes (2 to 8 separators, blocks of 1 to 9): how many runs
                             halt, and what stands before `one 011, then 1 01` near the right end
"""
import random
import collections
import itertools
import re
import sys

TM = "1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA"
T = {}
for _s, _row in enumerate(TM.split("_")):
    for _b in range(2):
        _t = _row[3 * _b:3 * _b + 3]
        T[(_s, _b)] = None if _t[2] == "-" else (int(_t[0]), 1 if _t[1] == "R" else -1, ord(_t[2]) - 65)
A, D = 0, 3
PL = re.compile(r"(100)+")
PR = re.compile(r"(011)+")
RD = ["1", "01", "111"]
LD = ["0", "10", "000"]


class Halt(Exception):
    pass


def tok(s, pat):
    """Cells -> runs (int) and the strings between them."""
    out, p = [], 0
    for m in pat.finditer(s):
        if m.start() > p:
            out.append(s[p:m.start()])
        out.append((m.end() - m.start()) // 3)
        p = m.end()
    if p < len(s):
        out.append(s[p:])
    return out


def push_back(lst, items):
    for it in items:
        if lst and type(lst[-1]) is type(it):
            lst[-1] = lst[-1] + it
        else:
            lst.append(it)


def push_front_rev(rev, items):
    """rev holds the right region reversed (rev[-1] is next to the head); put items in front of it."""
    items = list(items)
    while items:
        it = items.pop()
        if rev and type(rev[-1]) is type(it):
            rev[-1] = it + rev[-1]
        else:
            rev.append(it)


def fmt(t):
    return " ".join(str(x) for x in t)


class Sim:
    C = 3  # blocks of a long run kept in a window; a run of 2C or more is "long"

    def __init__(self, right=()):
        self.L = []                          # left region, left to right
        self.R = list(reversed(right))       # right region, reversed; the head is on its first cell
        self.st = D if right else A
        self.steps = 0
        self.sweeps = 0
        self.memo = {}
        self.log = None
        self.ended = False

    def right_tokens(self):
        return list(reversed(self.R))

    def step(self):
        c, L, R = self.C, self.L, self.R
        if self.st in (A, D) and R and isinstance(R[-1], int) and R[-1] >= 2 * c:
            k = R[-1] - c                    # shortcut R
            R[-1] = c
            push_back(L, [k])
            self.steps += 3 * k
            if k & 1:
                self.st = D - self.st
            return
        if (self.st == D and R and isinstance(R[-1], str) and R[-1][0] == "1"
                and L and isinstance(L[-1], int) and L[-1] >= 2 * c):
            k = L[-1] - c                    # shortcut L
            L[-1] = c
            self.steps += 7 * k
            old = R.pop()
            fw = []
            push_back(fw, ["11"] + ([k - 1] if k > 1 else []))
            push_back(fw, tok("0" + old, PR))
            push_front_rev(R, fw)
            return
        self.window()

    def window(self):
        c, L, R = self.C, self.L, self.R
        ls, lcut = "", False
        while L:
            it = L.pop()
            if isinstance(it, int):
                if it >= 2 * c:
                    L.append(it - c)
                    ls = "100" * c + ls
                    lcut = True
                    break
                ls = "100" * it + ls
            else:
                ls = it + ls
        rs, rcut = "", False
        while R:
            it = R.pop()
            if isinstance(it, int):
                if it >= 2 * c:
                    R.append(it - c)
                    rs += "011" * c
                    rcut = True
                    break
                rs += "011" * it
            else:
                rs += it
        key = (self.st, ls, rs, lcut, rcut)
        res = self.memo.get(key)
        if res is None:
            res = self.memo[key] = raw(*key)
        if self.log is not None:
            self.log.append((key, res))
        st, nl, nr, n, ended = res
        self.st = st
        self.steps += n
        push_back(L, tok(nl, PL))
        push_front_rev(R, tok(nr, PR))
        if ended:
            self.sweeps += 1
            self.ended = True

    def sweep(self):
        """Run until the head next extends the tape on the left in state D."""
        self.ended = False
        while not self.ended:
            self.step()


def raw(st, ls, rs, lcut, rcut):
    """Cell-by-cell run of a window (head on the first cell of rs) until the wall is back in a shortcut
    position at the far side of a cut run, or the head extends the tape on the left in state D.
    lcut / rcut: the window was cut out of a long run on that side (otherwise the tape ends there)."""
    padl, padr = (0 if lcut else 16), (0 if rcut else 40)
    tape = [0] * padl + [int(x) for x in ls + rs] + [0] * padr
    pos, lo, hi, n, first = padl + len(ls), padl, len(tape) - padr, 0, True
    while True:
        b = tape[pos]
        if not first:
            if st == D and pos < lo and not lcut:
                cells = "".join(map(str, tape[pos:]))
                return st, "", cells if rcut else cells.rstrip("0"), n, True
            if (rcut and b == 0 and st in (A, D) and hi > pos and (hi - pos) % 3 == 0
                    and all(tape[i] == (0, 1, 1)[(i - pos) % 3] for i in range(pos, hi))):
                break
            if (lcut and b == 1 and st == D and pos > 0 and pos % 3 == 0
                    and all(tape[i] == (1, 0, 0)[i % 3] for i in range(pos))):
                break
        first = False
        r = T[(st, b)]
        if r is None:
            raise Halt((ls, rs, n))
        tape[pos], pos, st = r[0], pos + r[1], r[2]
        n += 1
        if pos < 0 or pos >= len(tape):
            raise RuntimeError("the head left the window %r %r" % (ls, rs))
        if n > 10 ** 7:
            raise RuntimeError("window ran too long")
    left = "".join(map(str, tape[:pos]))
    right = "".join(map(str, tape[pos:]))
    if not lcut and set(left[:padl]) <= {"0"}:
        left = left[padl:]
    if not rcut:
        right = right.rstrip("0")
    return st, left, right, n, False


def show(st, ls, rs):
    return fmt(tok(ls, PL)) + " [" + "ABCDEF"[st] + "] " + fmt(tok(rs, PR))


# ---------------------------------------------------------------------------------------------------------

def cmd_check(path=None):
    f = open(path) if path else sys.stdin
    s, n, bad = Sim(), 0, 0
    for line in f:
        p = line.split()
        if len(p) != 3 or p[1] != "D":
            continue
        s.sweep()
        n += 1
        if s.steps != int(p[0]) or s.right_tokens() != tok(p[2], PR):
            bad += 1
            if bad <= 3:
                print("MISMATCH at sweep", n, s.steps, p[0])
    print("%d sweeps compared (to step %d): %d mismatches; %d windows remembered" % (n, s.steps, bad, len(s.memo)))
    return bad == 0


def cmd_run(n):
    s = Sim()
    s.log = []
    ends = 0
    for _ in range(n):
        s.sweep()
        ends += sum(1 for key, _ in s.log if not key[4])
        s.log = []
    print("%d sweeps, %d steps, no halt; %d visits to the right end; %d windows remembered"
          % (s.sweeps, s.steps, ends, len(s.memo)))
    print("tape:", fmt(s.right_tokens()))


def cmd_rules():
    print("wall going right, arriving at a right defect (long runs on both sides):")
    for x in (A, D):
        for d in RD:
            # an even run of 4 keeps the state; 3 blocks behind, 3 beyond
            st, l, r, n, _ = raw(x, "100" * 3, "011" * 4 + d + "011" * 3, True, True)
            went = "passes, leaves left defect `%s`, goes on in %s" % (tok(l, PL)[1], "ABCDEF"[st]) if r[0] == "0" \
                else "turns back; the cells from the head on read %s" % fmt(tok(r, PR))
            print("  %s at `%s`: %s" % ("ABCDEF"[x], d, went))
    print("wall going left (D on the first 1 of 11), arriving at a left defect:")
    for e in LD:
        st, l, r, n, _ = raw(D, "100" * 3 + e + "100" * 3, "11" + "011" * 3, True, True)
        if r[0] == "1":
            # let the wall go three more blocks so that the defect it leaves behind shows
            cells = "110" * 3 + r
            went = "passes; behind the wall the tape reads %s" % fmt(tok(cells[2:], PR))
        else:
            went = "turns back in %s; left defect becomes `%s`" % ("ABCDEF"[st], tok(l, PL)[1])
        print("  `%s`: %s" % (e, went))


BIG = 10 ** 9


class Cut(Sim):
    """The tape cut inside the last run: when the wall runs off into it, a left-going wall is handed back at
    once.  What the rest of the tape would have done in between is never looked at."""

    def __init__(self, right):
        Sim.__init__(self, right)
        self.outs = []

    def step(self):
        if self.st in (A, D) and len(self.R) == 1 and isinstance(self.R[0], int) and self.R[0] >= 2 * self.C:
            self.outs.append((self.sweeps, "AD"[self.st == D]))
            push_back(self.L, [BIG])
            self.R = [BIG, "11"]
            self.st = D
            return
        Sim.step(self)


def lift(t):
    return [x if isinstance(x, str) or x < 50 else BIG + x % 2 for x in t]


def ab(t):
    return tuple(x if isinstance(x, str) or x < 1000 else "even" if x % 2 == 0 else "odd" for x in t)


def cmd_cycle(J, t0, P, cross=2000):
    real = Sim()
    for _ in range(t0):
        real.sweep()
    start = lift(real.right_tokens()[:2 * J]) + [BIG]
    p = Cut(start)
    a0 = ab(p.right_tokens()[:2 * J])
    print("start (after sweep %d): %s" % (t0, fmt(a0)))
    ok = True
    for _ in range(2):
        p.outs, s0 = [], p.sweeps
        before = p.right_tokens()[:2 * J]
        lowest = list(before)
        for _ in range(P):
            p.sweep()
            lowest = [min(a, b) if isinstance(a, int) else a for a, b in zip(lowest, p.right_tokens()[:2 * J])]
        after = p.right_tokens()[:2 * J]
        same = ab(after) == a0
        ok &= same
        big = [i for i, x in enumerate(before) if isinstance(x, int) and x > 1000]
        per = collections.Counter((k - s0 + t0) % P for k, _ in p.outs)
        print("after %d sweeps: %s; long blocks change by %s, never below start %s; the wall leaves %d times, in "
              "the sweeps numbered %s mod %d" % (P, "same state" if same else "DIFFERENT",
                                                 [after[i] - before[i] for i in big],
                                                 [lowest[i] - before[i] for i in big], len(p.outs),
                                                 " ".join("%d(x%d)" % kv if kv[1] > 1 else str(kv[0])
                                                          for kv in sorted(per.items())), P))
    q, bad = Cut(start), 0
    for _ in range(cross):
        q.sweep()
        real.sweep()
        if ab(q.right_tokens()[:2 * J]) != ab(lift(real.right_tokens()[:2 * J])):
            bad += 1
    print("the cut tape against the real run over the next %d sweeps: %d mismatches" % (cross, bad))
    return ok and bad == 0


def cmd_periods(n):
    s, H = Sim(), []
    for _ in range(n):
        s.sweep()
        H.append(tuple(s.right_tokens()[:40]))
    a8 = lambda x: x if isinstance(x, str) else (x if x < 8 else 8 + x % 2)
    for J in range(1, 15):
        seq = [tuple(a8(x) for x in h[:2 * J]) for h in H]
        for p in [2 ** i for i in range(1, 18)]:
            if 4 * p > n:
                continue
            if all(seq[i] == seq[i - p] for i in range(n - 2 * p, n)):
                bad = [i for i in range(p, n) if seq[i] != seq[i - p]]
                bursts = []
                for i in bad:
                    if bursts and i - bursts[-1][1] <= p:
                        bursts[-1][1] = i
                    else:
                        bursts.append([i, i])
                print("first %2d separators: period %6d sweeps at the end of the run; %d stretches off the period, "
                      "starting at sweeps %s" % (J, p, len(bursts), " ".join(str(b[0]) for b in bursts[:24])))
                break
        else:
            print("first %2d separators: no period up to n/4" % J)


def cmd_halts(nl=2, nr=3, g=2):
    cnt, ex = collections.Counter(), []
    for a in range(nl + 1):
        for b in range(nr + 1):
            for les in itertools.product(LD, repeat=a):
                for lms in itertools.product(range(g + 1), repeat=a):
                    for rds in itertools.product(RD, repeat=b):
                        for rms in itertools.product(range(g + 1), repeat=b):
                            for lcut, rcut in ((True, True), (False, True), (True, False)):
                                ls = ("100" * 3 if lcut else "") + "".join(e + "100" * m for e, m in zip(les, lms))
                                body = "".join("011" * m + d for d, m in zip(rds, rms)) + ("011" * 3 if rcut else "")
                                for st, rs in ((A, body), (D, body), (D, "11" + body)):
                                    where = "inside" if lcut and rcut else "left end" if rcut else "right end"
                                    try:
                                        raw(st, ls, rs, lcut, rcut)
                                        cnt[(where, "no halt")] += 1
                                    except Halt:
                                        cnt[(where, "HALT")] += 1
                                        ex.append((len(ls) + len(rs), show(st, ls, rs)))
    for k in sorted(cnt):
        print("%-9s %-7s %d" % (k[0], k[1], cnt[k]))
    for _, e in sorted(ex)[:8]:
        print("  halts (tape ends at the right):", e)


def cmd_random(seed, runs, sweeps):
    random.seed(seed)
    halts, before = 0, collections.Counter()
    for _ in range(runs):
        t = [random.randint(1, 9)]
        for _ in range(random.randint(2, 8)):
            t += [random.choice(RD), random.randint(1, 7)]
        s, prev = Sim(t), None
        try:
            for i in range(sweeps):
                s.sweep()
                tail = tuple(s.R[:9])
                if i < 30 or tail == prev:
                    continue
                prev = tail
                tk = list(reversed(tail))
                for j in range(len(tk) - 2):
                    if tk[j + 1] == 1 and tk[j + 2] == "101" and isinstance(tk[j], str):
                        before[tk[j]] += 1
        except Halt:
            halts += 1
            print("HALT in sweep %d (step %d and a few more) from the tape  %s" % (s.sweeps + 1, s.steps, fmt(t)))
    print("%d runs of %d sweeps: %d halted" % (runs, sweeps, halts))
    print("separators standing before `one 011, then 1 01` (times seen):",
          ", ".join("%s: %d" % kv for kv in before.most_common()))


if __name__ == "__main__":
    a = sys.argv[1:]
    if not a:
        sys.exit(__doc__)
    if a[0] == "check":
        sys.exit(0 if cmd_check(*a[1:2]) else 1)
    elif a[0] == "run":
        cmd_run(int(a[1]))
    elif a[0] == "rules":
        cmd_rules()
    elif a[0] == "cycle":
        sys.exit(0 if cmd_cycle(int(a[1]), int(a[2]), int(a[3])) else 1)
    elif a[0] == "periods":
        cmd_periods(int(a[1]))
    elif a[0] == "tape":
        sim = Sim([int(x) if i % 2 == 0 else x for i, x in enumerate(a[2:])])
        try:
            for _ in range(int(a[1])):
                sim.sweep()
            print("%d sweeps, %d steps, no halt; tape: %s" % (sim.sweeps, sim.steps, fmt(sim.right_tokens())))
        except Halt:
            print("HALT in sweep %d" % (sim.sweeps + 1))
    elif a[0] == "random":
        cmd_random(*map(int, a[1:4]))
    elif a[0] == "halts":
        cmd_halts(*map(int, a[1:4]))
    else:
        sys.exit(__doc__)
