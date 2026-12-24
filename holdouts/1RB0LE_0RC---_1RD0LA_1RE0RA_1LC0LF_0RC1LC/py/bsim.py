"""Fast simulator of 1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC on blocks of 1s, from one right-end moment to the next.

A right-end moment: state E steps onto a new blank cell at the right end.  In every case seen the tape is then blocks
of 1s separated by single 0s and the last block is `11`; the simulator stops if it ever is not.  The tape is kept as
the list of block lengths without that last block.

Most bounces rewrite a small window at the rightmost block that breaks the pattern `... 1 big 1 big` (big = 4a+1,
a >= 1) and append a few blocks at the right end.  Such a rule is learned from the machine (c/bounce.c): the window is
run with five different regular tails; if the head stays inside the window and the five results agree, the rule is
stored, with its step count as a linear function of the tail (number of big blocks, and the sum of their a - 1).
Everything else (turns, long-range cases, short tails) is run on the machine itself, on as much of the tape as the
head needs.  So a rule is exact on the window it reads; what is assumed, and not proved, is that it does not depend on
the regular tail beyond the five tails tried.  `check` and the self-checks of `run` test that assumption against the
machine on the whole tape.

usage:  bsim.py check STEPS            every bounce is also run on the machine, tape and step count compared
        bsim.py run SECONDS [EVERY]    run for a time budget; every EVERY-th rule application is compared with the
                                       machine on the whole tape (default 20000); prints a line when the step count
                                       doubles and at every bounce that reaches the left end of the tape
"""
import ctypes, sys, os, time, subprocess, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
NAME = "1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC"


def load_lib():
    so = os.path.join(tempfile.gettempdir(), "libbounce_1RB0LE_0RC.so")
    src = os.path.join(HERE, "..", "c", "bounce.c")
    if not os.path.exists(so) or os.path.getmtime(so) < os.path.getmtime(src):
        subprocess.check_call(["gcc", "-O2", "-shared", "-fPIC", "-o", so, src])
    return ctypes.CDLL(so)


lib = load_lib()
lib.bounce.restype = ctypes.c_long
lib.bounce.argtypes = [ctypes.c_char_p, ctypes.c_long, ctypes.c_long, ctypes.c_long, ctypes.POINTER(ctypes.c_long)]
ONE = [b"\1" * i for i in range(4096)]

def cells_of(blocks):
    return b"\0".join(ONE[b] if b < 4096 else b"\1" * b for b in blocks)

def machine(blocks, leftpad):
    """Run one bounce on `blocks` + the final 11, with `leftpad` blank cells on the left (0: only the separator cell).
    Returns (status, new blocks without the final 11, steps, cells of left padding used)."""
    body = cells_of(blocks + [2])
    pad = leftpad if leftpad else 1
    buf = ctypes.create_string_buffer(b"\0" * pad + body + b"\0" * 8, pad + len(body) + 8)
    out = (ctypes.c_long * 3)()
    r = lib.bounce(buf, pad + len(body) + 8, pad + len(body), 1 << 62, out)
    if r == 1:
        return "halt", None, out[0], 0
    if r == 2:
        return "left", None, out[0], 0
    if r != 0:
        raise RuntimeError(f"bounce returned {r}")
    raw = buf.raw[:out[2]]
    if not leftpad and raw[0] != 0:
        return "left", None, out[0], 0
    used = pad - min(out[1], len(raw) - len(raw.lstrip(b"\0")))
    s = raw.strip(b"\0")
    if b"\0\0" in s:
        return "zz", None, out[0], 0
    nb = [len(x) for x in s.split(b"\0")]
    if nb[-1] != 2:
        return "end", None, out[0], 0
    return "ok", nb[:-1], out[0], (pad - out[1]) if leftpad else 0

def big(b):
    return b >= 5 and b % 4 == 1

CR = 4
TMIN = 12
VARIANTS = [[1, 5] * 6, [1, 5] * 7, [1, 5] * 3 + [1, 9] + [1, 5] * 4, [1, 5] * 4 + [1, 13] + [1, 5] * 3, [1, 5] * 8]

class Sim:
    def __init__(self, blocks, steps=0):
        self.LS = list(blocks); self.TA = []; self.TB = []; self.P = 0; self.S = 0
        self.steps = steps; self.rules = {}; self.count = {"rule": 0, "exact": 0, "direct": 0}
        self.leftmoves = 0; self.events = []; self.nb = 0
        self.settle()

    def tail_len(self):
        return len(self.TA) + len(self.TB)

    def tail_left(self):
        if self.TA: return self.TA[-1]
        if self.TB: return self.TB[0]
        return None

    def settle(self):
        LS, TA = self.LS, self.TA
        while LS:
            t = LS[-1]; f = self.tail_left()
            if f is None or f == 1:
                if not big(t): break
                self.P += 1; self.S += (t - 5) // 4
            else:
                if t != 1: break
            TA.append(LS.pop())

    def tail_first(self, k):
        if len(self.TA) < k and self.TB:
            self.TA = self.TB[::-1] + self.TA; self.TB = []
        return self.TA[-1:-k - 1:-1]

    def tokens(self):
        return self.LS + self.TA[::-1] + self.TB

    def learn(self, W):
        """W: window blocks (left part + CR tail blocks).  Returns ('rule', Wp, X, base, cP, cS) or ('grow',) or ('direct',)."""
        res = []
        VS = VARIANTS if W[-1] != 1 else [V[1:] for V in VARIANTS]
        for V in VS:
            st, nb, steps, _ = machine(W + V, 0)
            if st == "left": return ("grow",)
            if st != "ok": return ("direct",)
            res.append((nb, steps))
        V3 = VS[2]; o3 = res[2][0]; n3 = len(V3); cut = None
        for i in range(len(o3) - n3, -1, -1):
            if o3[i:i + n3] == V3: cut = i; break
        if cut is None: return ("direct",)
        Wp, X = o3[:cut], o3[cut + n3:]
        for V, (nb, _) in zip(VS, res):
            if nb != Wp + V + X: return ("direct",)
        if len(X) % 2 or any((i % 2 == 0) != (x == 1) or (i % 2 == 1 and not big(x)) for i, x in enumerate(X)): return ("direct",)
        s1, s2, s3, s4, s5 = (r[1] for r in res)
        cP = s2 - s1
        if s5 != s1 + 2 * cP: return ("direct",)
        cS = s3 - s5
        if s4 != s5 + 2 * cS: return ("direct",)
        return ("rule", Wp, X, s1 - 6 * cP, cP, cS)

    def direct(self, kind="direct"):
        toks = self.tokens(); n = len(toks); k = max(64, 2 * self.tail_len() + 32)
        while True:
            if k >= n:
                st, nb, steps, used = machine(toks, 64)
                if st == "left": raise RuntimeError("left padding too small")
                if st != "ok": return st
                if used > 0:
                    self.leftmoves += 1; self.events.append((self.nb, self.steps, used, toks[:12], nb[:12]))
                self.LS = nb; break
            st, nb, steps, _ = machine(toks[n - k:], 0)
            if st == "left": k *= 2; continue
            if st != "ok": return st
            self.LS = toks[:n - k] + nb; break
        self.TA = []; self.TB = []; self.P = 0; self.S = 0
        self.steps += steps; self.count[kind] += 1
        self.settle()
        return "ok"

    def bounce(self):
        self.nb += 1
        tl = self.tail_len()
        if tl - CR < TMIN or not self.LS:
            return self.direct("exact" if self.LS else "direct")
        cr = self.tail_first(CR)
        LS = self.LS
        for CL in (3, 5, 8, 12, 18, 26):
            if CL > len(LS): break
            key = (tuple(LS[-CL:]), tuple(cr))
            r = self.rules.get(key)
            if r is None:
                r = self.learn(list(key[0]) + cr); self.rules[key] = r
            if r[0] == "grow": continue
            if r[0] == "direct": return self.direct()
            _, Wp, X, base, cP, cS = r
            pc = sum(1 for x in cr if x != 1); sc = sum((x - 5) // 4 for x in cr if x != 1)
            self.steps += base + cP * (self.P - pc) + cS * (self.S - sc)
            del self.TA[-CR:]; self.P -= pc; self.S -= sc
            del LS[-CL:]; LS.extend(Wp)
            self.TB.extend(X); self.P += len(X) // 2; self.S += sum((x - 5) // 4 for x in X if x != 1)
            self.count["rule"] += 1
            self.settle()
            return "ok"
        return self.direct()


def first_moment():
    """The first right-end moment from blank tape, by the plain transition table: (step, blocks without the final 11)."""
    T = {}
    for i, p in enumerate(NAME.split("_")):
        for b in range(2):
            x = p[3 * b:3 * b + 3]
            T[(i, b)] = None if x == "---" else (int(x[0]), 1 if x[1] == "R" else -1, "ABCDEF".index(x[2]))
    tape = {}; p = hi = 0; s = 0
    for n in range(1, 1000):
        w, d, s2 = T[(s, tape.get(p, 0))]
        tape[p] = w; p += d; s = s2
        if p > hi:
            hi = p
            cells = "".join(str(tape.get(q, 0)) for q in range(min(tape), p)).strip("0")
            if s == 4 and cells.endswith("011") and "00" not in cells:
                return n, [len(x) for x in cells.split("0")][:-1]
    raise RuntimeError("no right-end moment found")


def front(sim):
    t = sim.tokens(); f = 0
    while 2 * f + 1 < len(t) and t[2 * f] == 1 and t[2 * f + 1] == 5: f += 1
    return f, len(t), sum(t) + len(t) + 2


def main(argv):
    if len(argv) < 2 or argv[0] not in ("check", "run"):
        print(__doc__); return 0
    step0, blocks0 = first_moment()
    sim = Sim(blocks0, step0); t0 = time.time()
    if argv[0] == "check":
        limit = int(float(argv[1])); every = 1; budget = float("inf")
    else:
        limit = None; budget = float(argv[1]); every = int(argv[2]) if len(argv) > 2 else 20000
    nxt = 10 ** 6; ev = 0; checked = 0
    while time.time() - t0 < budget and (limit is None or sim.steps < limit):
        if (every == 1 or sim.count["rule"] % every == every - 1) and sim.LS and sim.tail_len() - CR >= TMIN:
            st, nb, steps, _ = machine(sim.tokens(), 64); before = sim.steps
            st2 = sim.bounce()
            if st != "ok" or st2 != "ok" or sim.tokens() != nb or sim.steps - before != steps:
                print("COMPARISON WITH THE MACHINE FAILED at bounce", sim.nb, st, st2); return 1
            checked += 1
        else:
            st2 = sim.bounce()
        if st2 != "ok":
            print("STOP:", st2, "at bounce", sim.nb, "after step", sim.steps); print(sim.tokens()[-40:]); return 1
        while len(sim.events) > ev:
            e = sim.events[ev]; ev += 1
            if argv[0] == "run":
                print(f"left end reached: bounce {e[0]}, step {e[1]:.6e}, {e[2]} new cells, "
                      f"tape began {e[3]} and now begins {e[4]}", flush=True)
        if argv[0] == "run" and sim.steps >= nxt:
            f, n, cells = front(sim)
            print(f"steps {sim.steps:.4e}  bounces {sim.nb}  blocks {n}  cells {cells}  front {f}  "
                  f"compared {checked}  {time.time() - t0:.0f} s", flush=True)
            while nxt <= sim.steps: nxt *= 2
    f, n, cells = front(sim)
    c = sim.count
    print(f"{sim.nb} bounces to step {sim.steps}, no halt: {c['rule']} by a learned rule ({len(sim.rules)} windows), "
          f"{c['exact'] + c['direct']} on the machine; {checked} bounces compared with the machine on the whole tape, "
          f"all equal; tape {n} blocks, {cells} cells, plain front {f} pairs; left end reached {sim.leftmoves} times")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
