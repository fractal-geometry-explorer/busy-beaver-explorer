"""Run 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB--- by whole stretches of rounds: blocksim.py plus two jumps.

JUMP 1, rounds of a bar (`bar_run` and `nest_ticker` of lean/Nest.lean).  When the tape is

    L (1110)^a 0 (0111)^b 01101 B> W                with W a nest of gates around a counter,

j = b // 2 rounds are done at once (fewer if the innermost part is not a counter: then the jump stops before the
first tick that would reach it, which the flags of the gates tell): the bar becomes (1110)^(a+2j) 0 (0111)^(b-2j), each gate passes on every second
tick (its flag is a binary digit), and the counter takes its ticks seven at a time.  The step count is the exact sum
of the step counts of the rules used (lean/Tick.lean).

JUMP 2, the 7/5 loop (`reset_0` to `reset_2` of lean/Rounds.lean).  When the tape is

    L (1011)^p 100 (0111)^q 0 A> 11 0^inf            with q >= 6,

c = (q - 6) // 5 + 1 turns of the three-rule cycle are done at once: p grows by 7c and q shrinks by 5c.

Everything else is done by the moves of blocksim.py (sweeps over whole entries and single steps), so a tape the jumps
do not know is still run correctly, only slowly.  `--check` compares tape and step count with blocksim alone.

usage: python3 nestsim.py MOVES [--trace]     run from blank tape (a jump counts as one move)
       python3 nestsim.py --check SECONDS     the same run without jumps must pass through the same tapes
       python3 nestsim.py --selftest CASES    jumps on random small tapes against a direct run
"""
import sys

from blocksim import Halt, Sim

TAILS = ["011", "001", "0011", "00011", "010011", "000011", "001111"]
TICK_C = [19, 51, 31, 43, 19, 35, 39]   # tick_i takes 16 (n - 1) + TICK_C[i] steps on a block of n words
GROW = [0, 1, 0, 0, 0, 0, 1]            # words gained by tick_i


class Counter:
    def __init__(self, n, i):
        self.n, self.i = n, i

    def ticks(self, t):
        """t ticks; returns the steps taken."""
        steps = 0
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
            self.n += 2 * full
        for _ in range(rest):
            steps += 16 * (self.n - 1) + TICK_C[self.i]
            self.n += GROW[self.i]
            self.i = (self.i + 1) % 7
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
        ones = (t + 1) // 2 if self.flag else t // 2     # ticks that find the flag at 1
        zeros = t - ones                                   # ticks handed to the part behind
        steps = ones * (16 * (self.n - 1) + 19) + zeros * (16 * (self.n - 1) + 28)
        self.flag ^= t & 1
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

    def cap(self):
        return 0

    def ticks(self, t):
        raise AssertionError("tick into a part that is not understood")

    def tokens(self):
        return list(self.entries)

    def __repr__(self):
        return "?"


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
    def __init__(self, *a, jumps=True, **k):
        super().__init__(*a, **k)
        self.jumps = jumps
        self.jumped = {"rounds": 0, "resets": 0}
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
        n = self.take_rep(s, "0010")
        if n == 0 or depth > 400:
            return Opaque(keep)
        if sum(len(w) * c for w, c in s) <= 8:
            rest = "".join(w * c for w, c in reversed(s))
            if rest in TAILS:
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
        if b < 4 or self.pop(L) != "0":
            return False
        a = self.take_rep(L, "0111")
        if not L and deep:
            return False                       # ran out of the copied part: do not guess
        R = [e[:] for e in self.R]
        nest = self.parse_nest(R)
        if isinstance(nest, Opaque) or nest.n < 2:
            return False
        j = b // 2
        cap = nest.cap()
        if cap is not None:
            j = min(j, cap)                    # stop before a tick reaches a part that is not a nest
            if j < 2:
                return False
        # bar passes: round r (r = 0 .. j-1) is bar_pass with b - 2 - 2r in place of its b
        steps = 32 * (j * (b - 2) - j * (j - 1)) + 113 * j
        nest.n -= 1                            # the first word of the right part sits in the bar's edge during a tick
        steps += nest.ticks(j)
        nest.n += 1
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


def check(seconds):
    """Run with jumps and without for about `seconds`, and compare tape and step count after every jump.  The two
    runs do not stop at the same steps (a sweep is one move), so after a jump the run that is behind is moved on,
    without jumps, until they meet."""
    import time
    from blocksim import direct
    fast = NestSim()
    slow = NestSim(jumps=False)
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

    def nest(depth):
        if depth == 0:
            if rnd.random() < 0.25:
                return Opaque([[c, 1] for c in reversed("".join(rnd.choice("01") for _ in range(rnd.randint(0, 9))))])
            return Counter(rnd.randint(1, 5), rnd.randrange(7))
        return Gate(rnd.randint(1, 5), rnd.randint(0, 1), nest(depth - 1))

    for _ in range(cases):
        ctx = "".join(rnd.choice("01") for _ in range(rnd.randint(0, 12)))
        if rnd.random() < 0.8:
            a, b = rnd.randint(0, 6), rnd.randint(4, 40)
            left = ctx + "1110" * a + "0" + "0111" * b + "01101"
            state, right = "B", expand_tokens(nest(rnd.randint(0, 5)).tokens())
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
    return 0


def main():
    if sys.argv[1] == "--check":
        return check(float(sys.argv[2]))
    if sys.argv[1] == "--selftest":
        return selftest(int(sys.argv[2]))
    s = NestSim()
    if "--trace" in sys.argv:
        s.log = []
    try:
        for i in range(int(float(sys.argv[1]))):
            s.move()
            if s.log:
                print(s.steps, *s.log.pop())
            if i % 1_000_000 == 999_999:
                print(f"after {i + 1} moves: about 10^{len(str(s.steps)) - 1} steps, {len(s.L) + len(s.R)} entries",
                      file=sys.stderr, flush=True)
    except Halt:
        print("HALT at step", s.steps + 1)
    print(f"moves {s.moves} steps {s.steps} (about 10^{len(str(s.steps)) - 1}) jumped {s.jumped}")
    for at, text in s.learned:
        print(f"sweep found at step {at}: {text}")
    print(s.show()[:3000])
    return 0


if __name__ == "__main__":
    sys.exit(main())
