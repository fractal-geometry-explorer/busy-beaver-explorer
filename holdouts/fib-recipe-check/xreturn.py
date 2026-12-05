"""Return of X(n) = A> 00 (10)^n 01 to the X family, for 1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---.

This is the test of busycoq FIBv7's recipe (every member of a one-parameter family returns to the family, by cases on
residues).  The run from X(n) is made with the shared run-length accelerator tools/py/bbtools/rleaccel.py (blocks of
2 cells, proved cycle jumps; exact step counts).  An event is the head in A facing the blank left end; the accelerator
sees it 5 steps before the direct simulator does, with the right part then 00 (10)^(m-1) 01 for the direct event X(m).
Checked against tools-free direct simulation (holdouts/1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/c/from.c) for
n = 2, 4, 5, 7, 8, 9, 10, 12: same targets, step counts 5 lower.

usage: python3 holdouts/fib-recipe-check/xreturn.py N0 N1 SECONDS_EACH
prints: n, then ('X', m, events, steps) or ('none', events seen, steps reached, last event)
"""
import os, re, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "tools", "py", "bbtools"))
import rleaccel as R  # noqa: E402

M = "1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---"
K = 2
PX = re.compile(r"00((?:10)*)01")


def start(n):
    s = R.Sim(M, K)
    s.q, s.d = 0, 1
    right = "00" + "10" * n + "01"
    for j in reversed(range(0, len(right), K)):
        b = int(right[j:j + K], 2)
        if s.R[-1][0] == b:
            s.R[-1][1] += 1
        else:
            s.R.append([b, 1])
    return s


def right_word(s):
    _, Rr = s.stacks()
    return "".join(format(b, "0%db" % K) * c for b, c in reversed(Rr[1:])).rstrip("0")


def compress(t):
    out, i = [], 0
    while i < len(t):
        best = None
        for w in ("10", "010", "01", "0", "1"):
            n = 0
            while t.startswith(w, i + n * len(w)):
                n += 1
            if n and (best is None or n * len(w) > best[1] * len(best[0])):
                best = (w, n)
        w, n = best
        out.append(w if n == 1 else "(%s)^%d" % (w, n))
        i += n * len(w)
    return " ".join(out)


def ret(n, seconds):
    s = start(n)
    t0, k, last = time.time(), 0, None
    while time.time() - t0 < seconds:
        s.run(s.nmacro + 1)
        if s.halted:
            return ("HALT", s.steps)
        if s.d == -1 and len(s.L) == 1 and s.state() == 0:
            k += 1
            t = right_word(s)
            m = PX.fullmatch(t)
            if m:
                return ("X", len(m.group(1)) // 2 + 1, k, s.steps + 5)
            last = t
    return ("none", k, s.steps, compress(last)[:160] if last else "")


if __name__ == "__main__":
    for n in range(int(sys.argv[1]), int(sys.argv[2])):
        r = ret(n, float(sys.argv[3]))
        if n % 4 == 0 and n >= 4:
            assert r[:2] == ("X", (9 * n + 16) // 4), (n, r)
        print(n, r, flush=True)
