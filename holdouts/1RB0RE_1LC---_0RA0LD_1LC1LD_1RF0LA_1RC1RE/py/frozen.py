"""A frozen `2 0` is not safe: write lean/Frozen.lean, the kernel proof that one sweep-start tape built from it halts.

usage (from the repo root):  python3 holdouts/MACHINE/py/frozen.py [show]

Writes Frozen.lean for this machine and for the two other holdouts that run the same table (the twin
1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC, started in the state this table calls F, and the mirror
1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---, started in D with left and right exchanged): the same tape, in each
machine's own state names and orientation.

The tape, in the block notation of README.md (`4` the idle gadget, `D` = 1110, `.` = D, `(n)` = D^n):

    4 . 1 (4) 1 (2) 2 (4) 2 0 | R          (R: any tape that starts with a 1)

that is: the idle gadget, two 1-walls in the active stretch, the first runner, and, frozen right of it, a resting
runner touching a fused runner-and-1-wall (`2 0`).  Every piece occurs in the run from blank tape (the frozen `2 0`
first at step 1,979,130 of 1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE).  The head starts in F on the second cell of
the gadget, as at every sweep start.  The run (python3 ... show prints it, one line per sweep start):

* the first runner reaches the frozen `2 0` and merges with its `2` into a 1-wall: `1 0`, the `0` now the first runner;
* in the very next cycle the gadget, having absorbed the first wall, emits a new runner, so the `0` never moves
  again: `1 0` is frozen;
* the new runner fuses with that 1-wall next to the `0`: `0 0`; in the very next cycle the absorption of the second
  wall emits another runner, which freezes `0 0`;
* that runner reaches `0 0` and the machine halts (F reads 0 0 0 1), after 2,986 steps.

The head never goes left of cell -4 or right of cell 60 (the first cell of R), so the theorem holds for every R
that starts with a 1, whatever the rest of the tape holds.  Kernel only: the run is cut into pieces of at most
CHUNK steps, each closed by `rfl` on explicit tapes (lists of cells in front of `blank` on the left and of
`cons true R` on the right).
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
HOLD = os.path.dirname(os.path.dirname(HERE))
ST = "ABCDEF"
WORD = [4, -1, 1, -4, 1, -2, 2, -4, 2, 0]
CHUNK = 25
# machine, Lean namespace, rename of this table's states, mirrored
TARGETS = [
    ("1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE", "H135173", "ABCDEF", False),
    ("1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC", "H42815", "CDBEFA", False),
    ("1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---", "H54596", "CFBADE", True),
]


def table(m):
    t = {}
    for s, part in enumerate(m.split("_")):
        for r in range(2):
            x = part[3 * r:3 * r + 3]
            t[(s, r)] = None if x[2] == "-" else (int(x[0]), 1 if x[1] == "R" else -1, ord(x[2]) - 65)
    return t


def cells(word):
    c = []
    for v in word:
        c += [1, 1, 1, 0] * (-v) if v < 0 else [1] * v + [0]
    return c


def blocks(c):
    out, run, k = [], 0, 0
    for x in c:
        if x:
            k += 1
            continue
        if k == 3:
            run += 1
        else:
            if run:
                out.append("." if run == 1 else "(%d)" % run)
                run = 0
            out.append(str(k))
        k = 0
    if run:
        out.append("." if run == 1 else "(%d)" % run)
    return "".join(out)


class Side:
    """One side of the head: cells (nearest first) in front of a tail, `blank` or `cons true R` (or `R` once the
    true has been read into the other side).  The simulation builds the same terms as TM.step."""

    def __init__(self, cells, tail):
        self.c, self.t = list(cells), tail

    def head(self):
        if self.c:
            return self.c[0]
        assert self.t != "R", "read past the window"
        return 0 if self.t == "blank" else 1

    def drop(self):
        if self.c:
            self.c = self.c[1:]
        elif self.t == "cR":
            self.t = "R"

    def term(self):
        tl = {"blank": "blank", "cR": "(cons true R)", "R": "R"}[self.t]
        return "app %s %s" % (lst(self.c), tl)


def run(machine, ren, mirror):
    """Run `machine` from the tape WORD | 1 R (mirrored if asked) until it halts; return the trace of configurations."""
    T = table(machine)
    c = cells(WORD)
    if not mirror:
        l, r = Side([c[0]], "blank"), Side(c[1:], "cR")
    else:
        l, r = Side(c[2:], "cR"), Side([c[1], c[0]], "blank")
    s = ord(ren[ST.index("F")]) - 65
    trace = [(l.term(), r.term(), s)]
    while True:
        x = r.head()
        tr = T[(s, x)]
        if tr is None:
            return trace
        w, m, nx = tr
        if m == 1:
            r.drop()
            l = Side([w] + l.c, l.t)
        else:
            l0 = l.head()
            l.drop()
            r.drop()
            r = Side([l0, w] + r.c, r.t)
        s = nx
        trace.append((l.term(), r.term(), s))


def lst(xs):
    return "[" + ", ".join("true" if x else "false" for x in xs) + "]"


def cfg(c):
    l, r, s = c
    return "⟨%s, %s, .%s⟩" % (l, r, ST[s])


def lean(n, trace, machine, ns, mirror):
    cuts = list(range(0, n, CHUNK)) + [n]
    out = []
    out.append("import Machine\n")
    out.append("/-!\n# A frozen `2 0` can lead to a halt\n")
    out.append("Generated by `py/frozen.py`; do not edit by hand.  See that file and README.md (\"Frozen-part forms\").\n")
    out.append("The sweep-start tape `4 . 1 (4) 1 (2) 2 (4) 2 0 | R` (blocks `1^k 0`, `(n)` = n copies of `1110`, R any tape")
    out.append("that starts with a 1) halts after %d steps.  Every piece of it occurs in the run from blank tape: the idle" % (n + 1))
    out.append("gadget, 1-walls in the active stretch, the first runner, and a frozen runner touching a fused runner-and-wall")
    out.append("(`2 0`).  So no list of frozen-part forms that contains `2 0` and leaves the gaps between particles free can")
    out.append("be closed without a halt: a proof has to keep arithmetic relations between gaps and emission times.  Kernel")
    out.append("only.\n")
    if machine != TARGETS[0][0]:
        out.append("%s runs the table of %s with the states renamed%s; the tape and the run are the" % (machine, TARGETS[0][0], ", left and right exchanged" if mirror else ""))
        out.append("same, in this machine's state names%s.\n" % (" and mirrored (the window is left of the head, R further left)" if mirror else ""))
    out.append("-/\n")
    out.append("namespace %s\n\nopen TM\n\nset_option maxRecDepth 20000\n" % ns)
    for i in range(len(cuts) - 1):
        a, b = cuts[i], cuts[i + 1]
        out.append("theorem frozen20_part%d (R : Tape) :\n    steps %d %s = some %s := rfl\n" % (i, b - a, cfg(trace[a]), cfg(trace[b])))
    out.append("/-- The tape `4 . 1 (4) 1 (2) 2 (4) 2 0 | R`%s, the head on the second cell of the gadget in the rightward sweep state (a sweep start). -/" % (" mirrored" if mirror else ""))
    out.append("def frozen20Start (R : Tape) : Config := %s\n" % cfg(trace[0]))
    # chain
    chain = "frozen20_part%d R" % (len(cuts) - 2)
    for i in range(len(cuts) - 3, -1, -1):
        chain = "steps_seq trans (frozen20_part%d R) (%s)" % (i, chain)
    out.append("/-- The run reaches B reading 1 after %d steps (a halt at step %d in the bbchallenge count). -/" % (n, n + 1))
    out.append("theorem frozen20_reaches (R : Tape) :\n    steps %d (frozen20Start R) = some %s :=\n  steps_congr trans (by decide) (%s)\n" % (n, cfg(trace[n]), chain))
    out.append("/-- From this sweep-start tape the machine halts, for every tape R beyond the 60 cells of the window, after a 1. -/")
    out.append("theorem frozen20_halts (R : Tape) : TM.Halts trans (frozen20Start R) :=\n  ⟨%d, _, frozen20_reaches R, rfl⟩\n" % n)
    out.append("end %s\n" % ns)
    return "\n".join(out)


def main(argv):
    for machine, ns, ren, mirror in TARGETS:
        trace = run(machine, ren, mirror)
        n = len(trace) - 1
        print("%s: halts after %d steps (bbchallenge count %d)" % (machine, n, n + 1))
        if argv and argv[0] == "show":
            if machine == TARGETS[0][0]:
                show(machine)
            continue
        out = os.path.join(HOLD, machine, "lean", "Frozen.lean")
        with open(out, "w") as f:
            f.write(lean(n, trace, machine, ns, mirror))
        print("wrote", os.path.relpath(out, os.path.dirname(HOLD)))


def show(machine):
    """The sweep starts of the run, in block notation (this machine only)."""
    T = table(machine)
    c = cells(WORD)
    N = 400
    t = [0] * N
    b = 100
    t[b:b + len(c)] = c
    t[b + len(c)] = 1
    p, s, lo = b + 1, 5, b + 1
    while True:
        if s == 5 and t[p - 1] == 1 and not any(t[lo - 1:p - 1]):
            print("  ^" + blocks(t[p - 1:b + len(c)]))
        tr = T[(s, t[p])]
        if tr is None:
            print("  halt: F has read 0 0 0 and B reads the 1 right of them")
            return
        t[p] = tr[0]
        p += tr[1]
        s = tr[2]
        lo = min(lo, p)


if __name__ == "__main__":
    main(sys.argv[1:])
