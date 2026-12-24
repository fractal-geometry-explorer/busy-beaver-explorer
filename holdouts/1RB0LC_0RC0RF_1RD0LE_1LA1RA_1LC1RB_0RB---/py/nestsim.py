"""Run 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB--- by whole stretches of rounds: blocksim.py plus two jumps.

JUMP 1, rounds of a bar (`bar_run` and `nest_ticker` of lean/Nest.lean).  When the tape is

    L (1110)^a 0 (0111)^b 01101 B> W                with W a nest of gates around a counter,

j = b // 2 rounds are done at once (fewer if a visit would reach a part that is not understood): the bar becomes (1110)^(a+2j) 0 (0111)^(b-2j), each gate passes on every second
tick (its flag is a binary digit), and the counter takes its ticks seven at a time.  The step count is the exact sum
of the step counts of the rules used (lean/Tick.lean).

JUMP 2, the 7/5 loop (`reset_0` to `reset_2` of lean/Rounds.lean).  When the tape is

    L (1011)^p 100 (0111)^q 0 A> 11 0^inf            with q >= 6,

c = (q - 6) // 5 + 1 turns of the three-rule cycle are done at once: p grows by 7c and q shrinks by 5c.

THE FRONTIER (decode/NOTES.md, section "The frontier"; rules read off direct runs, tested, not Lean theorems).
Behind the gates the right part may hold a marker `001010` (class Frontier), the frontier in one of three waiting
phases (Phase), or one of two short-lived forms at the end of the tape (EndPhase).  Their rules are applied inside
jump 1, so a visit that reaches them no longer stops the jump.  If a visit meets a form no rule covers (Stuck), the
jump is cut to the visits before it, and that visit is walked by blocksim.

Everything else is done by the moves of blocksim.py (sweeps over whole entries and single steps), so a tape the jumps
do not know is still run correctly, only slowly.  `--check` compares tape and step count with blocksim alone.

usage: python3 nestsim.py MOVES [--trace] [START]   run from blank tape (a jump counts as one move); START is the
                                              state to start in, A by default.  D gives the run of the same-table
                                              partner 1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC (lean/Mirror.lean)
       python3 nestsim.py --check SECONDS [START]   the same run without jumps must pass through the same tapes
       python3 nestsim.py --check-frontier SECONDS [START]   the run with the frontier rules against the run without
       python3 nestsim.py --selftest CASES    jumps on random small tapes against a direct run
"""
import sys

from blocksim import Halt, N_PROVED, Sim

TAILS = ["011", "001", "0011", "00011", "010011", "000011", "001111", "", "10011"]
# The first seven are the counter's cycle.  The last two are short-lived forms at the end of the tape: a block with
# nothing behind it becomes tail 2 at its first tick (16 (n - 1) + 35 steps), and a block with 10011 behind it gains
# a word and becomes tail 4 (16 (n - 1) + 71 steps).
ENDS = ["0001111", "0111111"]     # behind a gate, at the end of the tape: two more short-lived forms (EndPhase)
TICK_C = [19, 51, 31, 43, 19, 35, 39]   # tick_i takes 16 (n - 1) + TICK_C[i] steps on a block of n words
GROW = [0, 1, 0, 0, 0, 0, 1]            # words gained by tick_i


class Stuck(Exception):
    """A tick reached a form the rules below do not cover."""


USED = {"wait 0": 0, "wait 1": 0, "wait 2": 0, "marker over a gate": 0, "marker at the counter": 0}   # rule uses
JOURNAL = []    # (object, attribute, old value) of every change made by ticks, so that a failed attempt can be undone
KEEP = [True]   # cyclerun.py switches the journal off while it works on a copy it can throw away


def sv(o, **kw):
    for k, v in kw.items():
        if KEEP[0]:
            JOURNAL.append((o, k, getattr(o, k, None)))
        setattr(o, k, v)


def undo():
    while JOURNAL:
        o, k, old = JOURNAL.pop()
        setattr(o, k, old)


class Counter:
    def __init__(self, n, i):
        self.n, self.i = n, i

    def ticks(self, t):
        """t ticks; returns the steps taken."""
        steps = 0
        if self.i >= 7 and t:
            steps = 16 * (self.n - 1) + (35 if self.i == 7 else 71)
            sv(self, n=self.n + (self.i == 8), i=2 if self.i == 7 else 4)
            t -= 1
        full, rest = divmod(t, 7)
        if full:
            # one cycle of seven from the present phase, counted with the block length as n + offset
            off, extra, n, i = 0, 0, self.n, self.i
            for _ in range(7):
                extra += off
                off += GROW[i]
                i = (i + 1) % 7
            # cycle m (m = 0 .. full-1) starts with n + 2m words
            steps += 16 * (7 * (full * (n - 1) + full * (full - 1)) + full * extra) + full * sum(TICK_C)
            sv(self, n=self.n + 2 * full)
        for _ in range(rest):
            steps += 16 * (self.n - 1) + TICK_C[self.i]
            sv(self, n=self.n + GROW[self.i], i=(self.i + 1) % 7)
        return steps

    def cap(self):
        return None                                        # any number of ticks

    def tokens(self):
        return [("0010", self.n), TAILS[self.i]]

    def __repr__(self):
        return f"(0010)^{self.n} {TAILS[self.i]}"


class Gate:
    def __init__(self, n, flag, inner):
        self.n, self.flag, self.inner = n, flag, inner

    def ticks(self, t):
        steps = 0
        n = self.n
        while t and isinstance(self.inner, (Phase, EndPhase)):
            # the frontier in one of its three waiting phases: the visit that reaches it comes back with the flag
            # still at 0 (phases 0 and 1) or with the marker put down (phase 2)
            t -= 1
            if self.flag:
                sv(self, flag=0)
                steps += 16 * (n - 1) + 19
                continue
            ph = self.inner
            if isinstance(ph, EndPhase):
                if ph.k == 0:
                    sv(self, inner=EndPhase(1))
                    steps += 16 * (n - 1) + 35
                    continue
                sv(self, __class__=Counter, n=n + 1, i=8)
                return steps + 16 * (n - 1) + 47 + (self.ticks(t) if t else 0)
            x = ph.x
            if not isinstance(x, (Gate, Counter)) or x.n < 3 or n < 1:
                raise Stuck(f"waiting frontier in front of {kind(x)}")
            USED[f"wait {ph.k}"] += 1
            if ph.k == 0:
                sv(x, n=x.n - 1)
                sv(ph, k=1)
                steps += 16 * n + 19
            elif ph.k == 1:
                sv(ph, k=2)
                steps += 16 * n + 15
            else:
                sv(x, n=x.n + 1)
                steps += 16 * n + 20 + x.ticks(1)
                sv(x, n=x.n - 1)
                sv(self, flag=1, inner=Frontier(x))
        if not t:
            return steps
        ones = (t + 1) // 2 if self.flag else t // 2     # ticks that find the flag at 1
        zeros = t - ones                                   # ticks handed to the part behind
        steps += ones * (16 * (n - 1) + 19) + zeros * (16 * (n - 1) + 28)
        sv(self, flag=self.flag ^ (t & 1))
        return steps + (self.inner.ticks(zeros) if zeros else 0)

    def cap(self):
        """How many ticks this gate can take before one is handed to a part that is not understood."""
        c = self.inner.cap()
        if c is None:
            return None
        return 2 * c + 1 if self.flag else 2 * c

    def tokens(self):
        inner = self.inner.tokens()
        if self.flag:
            return [("0010", self.n), "01"] + drop_first(inner)
        return [("0010", self.n), "0"] + inner

    def __repr__(self):
        return f"(0010)^{self.n} 0 {self.flag} [{self.inner!r}]"


class Opaque:
    """A right part that is not a nest: kept as it is, it must not be given a tick."""

    def __init__(self, entries):
        self.entries = [tuple(e) for e in reversed(entries)]   # tape order

    @classmethod
    def of(cls, cells):
        o = cls([])
        o.entries = [(cells, 1)]
        return o

    def cap(self):
        return 0

    def ticks(self, t):
        raise Stuck("unknown part: " + " ".join(w if n == 1 else f"({w})^n" if n > 3 else w * n for w, n in self.entries[:6])[:40])

    def tokens(self):
        return list(self.entries)

    def __repr__(self):
        return "?"


DEEP = 20000                      # gates the reader follows before it gives up
sys.setrecursionlimit(20 * DEEP)

PHASE = ["00", "011010", "001110"]
END_A = [268, 300, 220, 252, 284, 316, 348]     # step counts of the marker at the counter, see Frontier.ticks
END_C = [355, 499, 239, 275, 283, 443, 555]
END_R = [0, 16, 20, -28, -188]
END_S = [0, 1, 1, 2, 3, 4, 5]


class Phase:
    """The frontier while it waits: `00`, `011010` or `001110` in front of the part X behind it.  It only makes
    sense right behind a gate, which handles it (Gate.ticks)."""

    def __init__(self, k, x):
        self.k, self.x = k, x

    def cap(self):
        return None

    def ticks(self, t):
        raise Stuck("waiting frontier not behind a gate")

    def tokens(self):
        return [PHASE[self.k]] + self.x.tokens()

    def __repr__(self):
        return f"<{PHASE[self.k]}> {self.x!r}"


class EndPhase:
    """`0001111` (k = 0) or `0111111` (k = 1) behind a gate at the end of the tape: what the marker leaves when the
    counter's block length is 4 mod 5 after the shift.  Two visits later the gate in front of it is a counter
    again (Gate.ticks)."""

    def __init__(self, k):
        self.k = k

    def cap(self):
        return None

    def ticks(self, t):
        raise Stuck("end form not behind a gate")

    def tokens(self):
        return [ENDS[self.k]]

    def __repr__(self):
        return f"<{ENDS[self.k]}>"


class Frontier:
    """The marker `001010` in front of the part X behind it.  One visit carries it over the first block of X:

    in front of a gate of n words with flag f, the block is run as a bar against the part Y behind the gate, which
    takes t ticks, and comes back as a gate of n + 1 words with the marker behind it (n + f even) or as a gate of
    n + 2 words with the frontier waiting behind it (n + f odd);

    in front of the counter, the counter's block is run as a bar against the end of the tape (the 7/5 loop), and
    what comes back depends on the block length mod 5: a longer counter, or a gate with a new counter behind it.

    The rules and their step counts were read off direct runs on small tapes (decode/NOTES.md) and are tested by
    `--selftest` against direct runs; they are not Lean theorems yet."""

    def __init__(self, x):
        self.x = x

    def cap(self):
        return 0 if isinstance(self.x, Opaque) else None

    def tokens(self):
        return ["001010"] + self.x.tokens()

    def __repr__(self):
        return f"F {self.x!r}"

    def ticks(self, t):
        x = self.x
        if isinstance(x, Gate):
            n, f, y = x.n, x.flag, x.inner
            if n < 3 or not isinstance(y, (Gate, Counter, Frontier)):
                raise Stuck(f"marker in front of a gate of {min(n, 3)} words with {kind(y)} behind it")
            wait = (n + f) % 2 == 1
            t1 = n // 2 + 1 if f == 0 else (n + 1) // 2
            grown = n + 2 if wait else n + 1
            c = {(0, 0): 88, (0, 1): 87, (1, 0): 78, (1, 1): 79}[f, n % 2]
            steps = 8 * n * n + (65 * n + c) // 2 + y.ticks(t1)
            y = x.inner
            if not isinstance(y, (Gate, Counter)) or y.n < 3:
                raise Stuck(f"marker over a gate, then {kind(y)}")
            USED["marker over a gate"] += 1
            sv(y, n=y.n - 1)
            sv(self, __class__=Gate, n=grown, flag=0 if wait else 1, inner=Phase(0, y) if wait else Frontier(y))
        elif isinstance(x, Counter):
            n, i = x.n, x.i
            if n < 1 or i >= 7:
                raise Stuck("marker at an empty counter" if n < 1 else "marker at a short-lived end form")
            q, r = divmod(n + END_S[i], 5)               # n + 1 + shift = 5 q + r + 1
            steps, rem = divmod(56 * n * n + END_A[i] * n + END_C[i] + END_R[r], 5)
            assert rem == 0
            if r == 0:
                sv(self, __class__=Counter, n=7 * q + 2 - i, i=4)
            elif r == 1:
                sv(self, __class__=Counter, n=7 * q + 4 - i, i=1)
            elif r == 2:
                sv(self, __class__=Gate, n=7 * q + 4 - i, flag=1, inner=Counter(1, 0))
            elif r == 3:
                sv(self, __class__=Counter, n=7 * q + 6 - i, i=3)
            else:
                sv(self, __class__=Gate, n=7 * q + 6 - i, flag=1, inner=EndPhase(0))
            if self.n < 1:
                raise Stuck("marker at a short counter")
            USED["marker at the counter"] += 1
        else:
            raise Stuck(f"marker in front of {kind(x)}")
        return steps + (self.ticks(t - 1) if t > 1 else 0)


class Top:
    """The right part as the bar meets it.  A block at the front lends its first word to the bar's edge during a
    tick, so it counts one word less.  A marker at the front is carried over its block as inside the nest, in 16
    steps less.  A waiting frontier at the front moves on faster than behind a gate: `00` goes straight to
    `001110` (3 steps besides the bar's pass), `011010` straight to the marker (13 steps less than the pass alone),
    `001110` to the marker with one tick of the part behind it (8 steps less)."""

    def __init__(self, x):
        self.x = x

    def ticks(self, j):
        steps = 0
        while j and not isinstance(self.x, (Gate, Counter)):
            t = self.x
            if isinstance(t, Frontier):
                steps += t.ticks(1) - 16                  # t is a gate or a counter now
            elif isinstance(t, Phase):
                x = t.x
                if not isinstance(x, (Gate, Counter)) or x.n < 3:
                    raise Stuck(f"waiting frontier at the front, then {kind(x)}")
                if t.k == 0:
                    sv(x, n=x.n - 1)
                    sv(t, k=2)
                    steps += 3
                elif t.k == 1:
                    sv(self, x=Frontier(x))
                    steps -= 13
                else:
                    sv(x, n=x.n + 1)
                    steps += x.ticks(1) - 8
                    sv(x, n=x.n - 1)
                    sv(self, x=Frontier(x))
            else:
                raise Stuck(f"{kind(t)} at the front")
            j -= 1
        if j:
            t = self.x
            if t.n < 2:
                raise Stuck("block of one word at the front")
            sv(t, n=t.n - 1)
            steps += t.ticks(j)
            sv(t, n=t.n + 1)
        return steps


def kind(x):
    if isinstance(x, (Gate, Counter)):
        return f"a {type(x).__name__.lower()} of {x.n if x.n < 3 else 'many'} words"
    return {Opaque: "an unknown part", Phase: "a waiting frontier", Frontier: "a marker", EndPhase: "an end form"}[type(x)]


def drop_first(tokens):
    """The token list without its first cell."""
    if not tokens:
        return []
    t = tokens[0]
    if isinstance(t, str):
        return ([t[1:]] if len(t) > 1 else []) + tokens[1:]
    w, n = t
    return [w[1:]] + ([(w, n - 1)] if n > 1 else []) + tokens[1:]


class NestSim(Sim):
    def __init__(self, *a, jumps=True, frontier=True, **k):
        super().__init__(*a, **k)
        self.jumps = jumps
        self.frontier = frontier           # False: only gates and the counter are read, as in the first version
        self.jumped = {"rounds": 0, "resets": 0}
        self.stuck = {}                    # why jumps over rounds were cut short
        self.refused = {}                  # why a bar was walked instead
        self.log = None
        self.idle, self.learning, self.learned = 0, False, []

    # --- reading a side without changing it ------------------------------------------------------------------------
    def take_rep(self, s, x):
        n = 0
        while True:
            m = self.take(s, x)
            if not m:
                if self.peek(s, len(x)) == x:
                    for _ in x:
                        self.pop(s)
                    m = 1
                else:
                    return n
            n += m

    def peek(self, s, k):
        """The k cells of side s nearest the head, without changing s."""
        return self.cells([e[:] for e in s[-k:]], k)

    def parse_nest(self, s, depth=0):
        """The side s (a working copy, used up) as a nest: gates around a counter, to the end of the tape.  A part
        that does not fit is returned as Opaque, with the gates in front of it."""
        keep = [e[:] for e in s]
        six = self.peek(s, 6) if self.frontier else ""
        if six == "001010" or six == "000010" or six in PHASE:
            if depth > DEEP:
                return Opaque(keep)
            k = 6 if six == "001010" else 2 if six == "000010" else 6
            self.cells(s, k)
            x = self.parse_nest(s, depth + 1)
            return Frontier(x) if six == "001010" else Phase(0 if six == "000010" else PHASE.index(six), x)
        if self.frontier and len(s) <= 7 and sum(len(w) * c for w, c in s) == 7:
            rest = "".join(w * c for w, c in reversed(s))
            if rest in ENDS:
                del s[:]
                return EndPhase(ENDS.index(rest))
        n = self.take_rep(s, "0010")
        if n == 0 or depth > DEEP:
            return Opaque(keep)
        if len(s) <= 8 and sum(len(w) * c for w, c in s) <= 8:
            rest = "".join(w * c for w, c in reversed(s))
            if rest in TAILS and (self.frontier or TAILS.index(rest) < 7):
                del s[:]
                return Counter(n, TAILS.index(rest))
        two = self.cells(s, 2)
        if two not in ("01", "00"):
            return Opaque(keep)
        self.push_plain(s, "0")
        inner = self.parse_nest(s, depth + 1)
        del s[:]
        return Gate(n, int(two == "01"), inner)

    @staticmethod
    def push_plain(s, c):
        if s and s[-1][0] == c:
            s[-1][1] += 1
        else:
            s.append([c, 1])

    def write(self, s, tokens, side):
        """Put tokens (tape order) on side s; for the left side the last token ends up nearest the head."""
        seq = tokens if side == "L" else list(reversed(tokens))
        for t in seq:
            if isinstance(t, str):
                for c in (t if side == "L" else reversed(t)):
                    self.push(s, c, side)
            else:
                w, n = t
                if n > 0:
                    self.put(s, w[::-1] if side == "L" else w, n, side)

    # --- jump 1 ---------------------------------------------------------------------------------------------------
    def jump_rounds(self):
        if self.state != "B" or self.peek(self.L, 5) != "10110":
            return False
        top = 30
        L = [e[:] for e in self.L[-top:]]
        deep = len(self.L) - len(L)
        if self.cells(L, 5) != "10110":
            return False
        b = self.take_rep(L, "1110")
        if b < 2 or self.pop(L) != "0":
            return self.no("bar shorter than 2 words" if b < 2 else "no bar")
        a = self.take_rep(L, "0111")
        if not L and deep:
            return False                       # ran out of the copied part: do not guess
        R = [e[:] for e in self.R]
        nest = self.parse_nest(R)
        if isinstance(nest, Opaque):
            return self.no("bar in front of an unknown part")
        j = b // 2
        cap = nest.cap()
        if cap is not None:
            j = min(j, cap)                    # stop before a tick reaches a part that is not a nest
            if j < 1:
                return self.no("an unknown part is reached at the next visit")
        top = Top(nest)
        lo, hi = 0, None                       # lo ticks are known to go through, hi ticks are known not to
        while True:
            del JOURNAL[:]
            try:
                steps = top.ticks(j)
                break
            except Stuck as why:
                self.stuck[str(why)] = self.stuck.get(str(why), 0) + 1
                undo()
                hi = j
                # the largest number of ticks that goes through, by bisection
                while hi - lo > 1:
                    mid = (lo + hi) // 2
                    try:
                        top.ticks(mid)
                        lo = mid
                    except Stuck:
                        hi = mid
                    undo()
                j = lo
                if j < 1:
                    return self.no("stuck at the next visit: " + str(why))
        nest = top.x
        # bar passes: round r (r = 0 .. j-1) is bar_pass with b - 2 - 2r in place of its b
        steps += 32 * (j * (b - 2) - j * (j - 1)) + 113 * j
        self.steps += steps
        del self.L[deep:]
        self.L.extend(L)
        self.write(self.L, [("1110", a + 2 * j), "0", ("0111", b - 2 * j), "01101"], "L")
        del self.R[:]
        self.write(self.R, nest.tokens(), "R")
        self.jumped["rounds"] += j
        if self.log is not None:
            self.log.append(("rounds", j, a, b, repr(nest)))
        return True

    def no(self, why):
        self.refused[why] = self.refused.get(why, 0) + 1
        return False

    # --- jump 2 ---------------------------------------------------------------------------------------------------
    def jump_resets(self):
        if self.state != "A" or len(self.R) != 1 or self.R[0] != ["1", 2]:
            return False
        if self.peek(self.L, 1) != "0":
            return False
        top = 30
        L = [e[:] for e in self.L[-top:]]
        deep = len(self.L) - len(L)
        if self.pop(L) != "0":
            return False
        q = self.take_rep(L, "1110")
        if q < 6 or self.cells(L, 3) != "001":
            return False
        p = self.take_rep(L, "1101")
        if not L and deep:
            return False
        c = (q - 6) // 5 + 1
        self.steps += c * (112 * q - 196) - 280 * c * (c - 1)
        del self.L[deep:]
        self.L.extend(L)
        self.write(self.L, [("1011", p + 7 * c), "100", ("0111", q - 5 * c), "0"], "L")
        self.jumped["resets"] += c
        if self.log is not None:
            self.log.append(("resets", c, p, q))
        return True

    def move(self):
        if self.jumps and (self.jump_rounds() or self.jump_resets()):
            self.moves += 1
            self.idle = 0
            return "jump"
        kind = super().move()
        if kind == "sweep" and self.last_n >= 50:
            self.idle = 0
        else:
            self.idle += 1
            if self.jumps and self.idle > 3000 and not self.learning:
                # nothing long has been crossed for a while: is a sweep being walked word by word?
                self.learning = True
                text = self.learn()
                self.learning = False
                self.idle = 0
                if text:
                    self.learned.append((self.steps, text))
                    if self.log is not None:
                        self.log.append(("new sweep", text))
        return kind


def norm(sim):
    l, q, r = sim.expand()
    return l.lstrip("0"), q, r.rstrip("0")


def same_side(s1, s2):
    """Do two sides spell the same cells?  The entries may be bracketed differently, and counts are too large to
    write the cells out: a long stretch where both sides are periodic is compared on its first p + q cells (two
    strings with periods p and q that agree that far agree throughout), then skipped."""
    a = [[w, len(w) * n, 0] for w, n in reversed(s1)]      # word, cells left, offset into the word
    b = [[w, len(w) * n, 0] for w, n in reversed(s2)]
    i = j = 0
    while i < len(a) and j < len(b):
        (w1, r1, o1), (w2, r2, o2) = a[i], b[j]
        m = min(r1, r2)
        for k in range(min(m, len(w1) + len(w2))):
            if w1[(o1 + k) % len(w1)] != w2[(o2 + k) % len(w2)]:
                return False
        a[i][1] -= m
        a[i][2] = (o1 + m) % len(w1)
        b[j][1] -= m
        b[j][2] = (o2 + m) % len(w2)
        if a[i][1] == 0:
            i += 1
        if b[j][1] == 0:
            j += 1
    rest = a[i:] if i < len(a) else b[j:]
    for w, r, o in rest:                                    # beyond the shorter side: blank
        if any(w[(o + k) % len(w)] != "0" for k in range(min(r, len(w)))):
            return False
    return True


def same_tape(x, y):
    return x.state == y.state and same_side(x.L, y.L) and same_side(x.R, y.R)


def check_frontier(seconds, start="A"):
    """Run with the frontier rules and without, and compare tape and step count after every jump of the first run.
    The second run walks what the first one jumps, so it falls behind quickly; the comparison stops when it has
    used its time."""
    import time
    new, old = NestSim(state=start), NestSim(state=start, frontier=False)
    t0 = time.time()
    n = met = 0
    while time.time() - t0 < seconds:
        if new.move() != "jump":
            continue
        n += 1
        while old.steps < new.steps and time.time() - t0 < 2 * seconds:
            old.move()
        if old.steps < new.steps:
            n -= 1
            break
        if old.steps != new.steps:
            print(f"jump {n}: the other run has no stop at step {new.steps}; not compared")
            continue
        if not same_tape(old, new):
            print("MISMATCH after jump", n, "at step", new.steps)
            print(new.show()[-1500:])
            print(old.show()[-1500:])
            return 1
        met += 1
    print(f"ok: {met} of {n} jumps compared, the last at about 10^{len(str(new.steps)) - 1} steps ({new.moves} moves with"
          f" the frontier rules, {old.moves} without): same tape and step count")
    print(f"frontier rules used: {USED}")
    return 0


def check(seconds, start="A"):
    """Run with jumps and without for about `seconds`, and compare tape and step count after every jump.  The two
    runs do not stop at the same steps (a sweep is one move), so after a jump the run that is behind is moved on,
    without jumps, until they meet."""
    import time
    from blocksim import direct
    fast = NestSim(state=start)
    slow = NestSim(state=start, jumps=False)
    n = met = 0
    t0 = time.time()
    while time.time() - t0 < seconds:
        if fast.move() != "jump":
            continue
        n += 1
        tries = 0
        while slow.steps != fast.steps and tries < 5_000_000:
            tries += 1
            if slow.steps < fast.steps:
                slow.move()
            else:
                Sim.move(fast)
        if slow.steps != fast.steps:
            a, b = (slow, fast) if slow.steps < fast.steps else (fast, slow)
            gap = b.steps - a.steps
            if gap > 20_000_000:
                print(f"jump {n}: the runs did not meet within {tries} moves (gap {gap}); not compared")
                continue
            l, q, r = a.expand()
            l, q, r, _ = direct(l, q, r, gap)
            same = (l.lstrip("0"), q, r.rstrip("0")) == norm(b)
        else:
            same = norm(slow) == norm(fast)
        if not same:
            print("MISMATCH after jump", n, "at step", fast.steps, "slow at", slow.steps)
            print(fast.show())
            print(slow.show())
            return 1
        met += 1
    print(f"ok: {n} jumps ({fast.jumped}), compared {met} times, last at step {fast.steps}: same tape and step count as the run without jumps")
    return 0


def expand_tokens(tokens):
    return "".join(t if isinstance(t, str) else t[0] * t[1] for t in tokens)


def selftest(cases, seed=1):
    """Random small tapes: a bar in front of a random nest (or a nest with junk at its core), and the 7/5 loop.
    Each jump is compared, tape and step count, with a direct cell-by-cell run of the same number of steps."""
    import random
    from blocksim import direct
    rnd = random.Random(seed)
    done = {"rounds": 0, "resets": 0, "no jump": 0}

    def nest(depth, marks=True):
        big = rnd.choice((5, 5, 9, 14))
        if depth == 0:
            if rnd.random() < 0.2:
                return Opaque([[c, 1] for c in reversed("".join(rnd.choice("01") for _ in range(rnd.randint(0, 9))))])
            x = Counter(rnd.randint(1, big), rnd.randrange(7))
        else:
            x = Gate(rnd.randint(1, big), rnd.randint(0, 1), nest(depth - 1))
            if marks and rnd.random() < 0.3 and isinstance(x.inner, (Gate, Counter)):
                x.inner = Phase(rnd.randrange(3), x.inner)         # the frontier waiting behind this gate
        if marks and rnd.random() < 0.25:
            x = Frontier(x)                                         # the marker in front of this part
            if depth and rnd.random() < 0.5:
                x = Gate(rnd.randint(1, big), rnd.randint(0, 1), x)
        return x

    for _ in range(cases):
        ctx = "".join(rnd.choice("01") for _ in range(rnd.randint(0, 12)))
        if rnd.random() < 0.8:
            a, b = rnd.randint(0, 6), rnd.choice((2, 3, rnd.randint(4, 40), rnd.randint(4, 40)))
            left = ctx + "1110" * a + "0" + "0111" * b + "01101"
            x = nest(rnd.randint(0, 5))
            if rnd.random() < 0.2 and isinstance(x, (Gate, Counter)):
                x = Phase(rnd.randrange(3), x)                      # the frontier waiting right in front of the bar
            if rnd.random() < 0.1:
                y = x
                while isinstance(y, Gate) and isinstance(y.inner, Gate):
                    y = y.inner
                if isinstance(y, Gate) and isinstance(y.inner, Counter):
                    y.inner = EndPhase(rnd.randrange(2))            # an end form behind the last gate
                elif isinstance(y, Counter):
                    y.i = rnd.choice((7, 8))                        # a counter with one of the two short-lived tails
            state, right = "B", expand_tokens(x.tokens())
        else:
            p, q = rnd.randint(0, 6), rnd.randint(6, 60)
            left, state, right = ctx + "1011" * p + "100" + "0111" * q + "0", "A", "11"
        sim = NestSim(left, state, right)
        if sim.move() != "jump":
            done["no jump"] += 1
            continue
        l, q, r, n = direct(left, state, right, sim.steps)
        if n != sim.steps or (l.lstrip("0"), q, r.rstrip("0")) != norm(sim):
            print("MISMATCH", left, state, right, "after", sim.steps, "steps")
            print(" jump  ", *norm(sim))
            print(" direct", l.lstrip("0"), q, r.rstrip("0"), "after", n)
            return 1
        done["resets" if state == "A" else "rounds"] += 1
    print(f"ok: {done}; every jump equal to a direct run, tape and step count")
    print(f"frontier rules used in jumps that went through or were tried: {USED}")
    return 0


def main():
    args = [a for a in sys.argv[1:] if a != "--trace"]
    start = args[-1] if args[-1] in "ABCDEF" else "A"
    if args[0] == "--check":
        return check(float(args[1]), start)
    if args[0] == "--check-frontier":
        return check_frontier(float(args[1]), start)
    if args[0] == "--selftest":
        return selftest(int(args[1]))
    import os
    import pickle
    import time
    from blocksim import RULE_ARGS, add_rule
    s = NestSim(state=start)
    target = int(float(args[0]))
    ckpt = os.environ.get("LR_CKPT")               # set by the project's long-run wrapper: save and resume there
    state_file = os.path.join(ckpt, "state.pickle") if ckpt else None
    if state_file and os.path.exists(state_file):
        with open(state_file, "rb") as fh:
            saved = pickle.load(fh)
        for rule in saved.pop("rules"):
            add_rule(*rule)
        s.__dict__.update(saved)
    if "--trace" in sys.argv:
        s.log = []

    def digits(n):
        return (n.bit_length() * 30103) // 100000   # about log10, without writing the number out

    def save():
        saved = dict(s.__dict__, rules=RULE_ARGS[N_PROVED:])
        saved["log"] = None
        with open(state_file + ".tmp", "wb") as fh:
            pickle.dump(saved, fh, protocol=4)
            fh.flush()
            os.fsync(fh.fileno())
        os.rename(state_file + ".tmp", state_file)
        with open(os.path.join(ckpt, "PROGRESS.tmp"), "w") as fh:
            fh.write(f"moves {s.moves} steps about 10^{digits(s.steps)} entries {len(s.L) + len(s.R)}\n")
        os.rename(os.path.join(ckpt, "PROGRESS.tmp"), os.path.join(ckpt, "PROGRESS"))

    last = saved_at = time.time()
    halted = False
    try:
        while s.moves < target:
            s.move()
            if s.log:
                print(s.steps, *s.log.pop())
            if s.moves % 64 == 0:
                now = time.time()
                if now - last > 60:
                    last = now
                    print(f"after {s.moves} moves: about 10^{digits(s.steps)} steps, {len(s.L) + len(s.R)} entries",
                          file=sys.stderr, flush=True)
                if state_file and now - saved_at > 240:
                    save()
                    saved_at = time.time()
    except Halt:
        halted = True
        print("HALT at step", s.steps + 1)
    if state_file:
        save()
    text = str(s.steps) if digits(s.steps) < 4000 else f"a number of {digits(s.steps)} digits"
    print(f"moves {s.moves} steps {text} (about 10^{digits(s.steps)}) jumped "
          + ", ".join(f"{k}: about 10^{digits(v)}" if digits(v) > 30 else f"{k}: {v}" for k, v in s.jumped.items()))
    for why, n in sorted(s.stuck.items(), key=lambda kv: -kv[1]):
        print(f"jump cut short {n} times: {why}")
    for why, n in sorted(s.refused.items(), key=lambda kv: -kv[1]):
        print(f"bar walked {n} times: {why}")
    for at, text in s.learned:
        print(f"sweep found at step {at}: {text}")
    print(s.show()[:3000])
    return 0


if __name__ == "__main__":
    sys.exit(main())
