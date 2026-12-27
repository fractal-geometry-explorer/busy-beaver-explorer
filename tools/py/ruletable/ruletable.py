"""Rule tables for long runs in Lean's kernel (tools/lean/TM/RuleTable.lean).

usage: python3 ruletable.py [--KIND] MACHINE EXPONENT [SECONDS]         how many rules and uses reach 10^EXPONENT steps
       python3 ruletable.py --lean KIND MACHINE EXPONENT [USES [J]]     write holdouts/MACHINE/lean/LongKernel.lean

KIND says what a rule is about:
  whole   the whole tape (whole.py): for machines whose tape has few runs; long sequences of rules join well
  turn    the part of the tape it reads, up to the next turn at the right end of a pass (local.py)
  sweep   the same, up to the next sweep over a run: fewer rules, more uses
Without a KIND, all three are tried.  The kernel runs 2^J uses of rules at a time (default 9).

Nothing here is trusted: Lean's kernel checks every rule, with the hints recorded in `ops` and `seq`, and does the run itself.
"""

import os
import subprocess
import sys

from local import Local
from whole import Halt, Search, Stuck

KINDS = ["whole", "turn", "sweep"]


def digits(n):
    return len(str(n)) - 1 if n < 10**4000 else int(n.bit_length() * 0.30103)


def search(m, kind, tgt, tm):
    """The rules, as `dict(src, F, end, dst, G, st, d, ops or seq)` with shapes (letter, left, right); the rules to try after
    each rule (None: at the start); the sweeps; the steps after each use."""
    k = Search(m) if kind == "whole" else Local(m, kind == "turn")
    k.n = 0
    k.why = ""
    try:
        k.run(10**tgt, tm)
    except (Stuck, Halt) as e:
        k.why = repr(e)
    return k


def rules(k, kind, tgt, uses):
    if kind == "whole":
        E = [dict(l, src=k.shl[l["src"]], dst=k.shl[l["dst"]], end=(True, True)) for l in k.all]
        succ = {l["id"]: [x["id"] for x in k.lem.get(l["dst"], [])] for l in k.all}
        succ[None] = [x["id"] for x in k.lem[0]]
        return E, succ, min(uses, len(k.trace))
    succ, steps = k.replay(10**tgt, uses)
    need = {i for v in succ.values() for i in v}
    for l in reversed(k.all):
        if l["id"] in need:
            need |= {i for i, j in l.get("seq", [])}
    ids = sorted(need)
    new = {i: n for n, i in enumerate(ids)}
    E = []
    for i in ids:
        l = k.all[i]
        e = dict(l, src=(l["q"],) + l["P"], dst=(l["q2"],) + l["D"])
        if "seq" in l:
            e["seq"] = [(new[a], J) for a, J in l["seq"]]
        E.append(e)
    return E, {new.get(p): [new[i] for i in v] for p, v in succ.items()}, len(steps)


# ---- Lean text
def lst(l):
    return "[" + ", ".join(l) + "]"


def F(f):
    f = list(f)
    while len(f) > 1 and f[-1] == 0:
        f.pop()
    return lst(map(str, f))


def tree(names):
    def go(lo, hi):
        if hi - lo == 1:
            return "(.leaf %s)" % names[lo]
        m = (lo + hi) // 2
        return "(.node %d %s %s)" % (m, go(lo, m), go(m, hi))

    return go(0, len(names))


def bool_(b):
    return "true" if b else "false"


class Names:
    """Words and shapes, numbered as they come up."""

    def __init__(s):
        s.w = {}
        s.s = {(0, (), ()): 0}

    def word(s, w):
        return "w%d" % s.w.setdefault(w, len(s.w))

    def shape(s, x):
        return s.s.setdefault(x, len(s.s))

    def side(s, S):
        return lst("(%s, %s)" % (s.word(w), bool_(kd)) for kd, w in S)

    def op(s, o):
        if o[0] == "P":
            return ".plain %d" % o[1]
        if o[0] == "F":
            return ".fetchR" if o[1] else ".fetchL"
        if o[0] == "X":
            return ".sweep %d" % o[2]
        return ".pack%s 64 %d %s" % ("R" if o[1] else "L", o[2], lst("(%s, %s)" % (s.word(w), F(n)) for w, n in o[3]))


def entry(N, i, l):
    D = []
    if l["d"]:
        D = [(e // P if P and e > 0 else 0, -e // P if P and e < 0 else 0) for e, (a, P) in zip(l["d"], l["F"])]
    if "ops" in l:
        how = ".base " + lst(map(N.op, l["ops"]))
    else:
        how = ".chain " + lst(
            "(%d, %s)" % (a, "none" if J is None else "some " + F((J[0] - 1,) + tuple(J[1:]))) for a, J in l["seq"]
        )
    G = [lst(map(str, g[: v + 2])) if D else F(g) for v, g in enumerate(l["G"])]
    return "def r%d : Entry := ⟨%d, %s, %s, %s, %d, %s, %s, %s, %s⟩" % (
        i,
        N.shape(l["src"]),
        bool_(l["end"][0]),
        bool_(l["end"][1]),
        lst("(%d, %d)" % x for x in l["F"]),
        N.shape(l["dst"]),
        lst(G),
        F(l["st"]),
        lst("(%d, %d)" % x for x in D),
        how,
    )


def lean(m, hid, kind, tgt, uses, j, chunk=25):
    """The Lean file: a text that prints log2 of the steps, and a function that gives the file for a bound."""
    from whole import root

    k = search(m, kind, tgt, 60)
    E, succ, uses = rules(k, kind, tgt, uses)
    stages = uses // 2**j
    N = Names()
    rows = [entry(N, i, l) for i, l in enumerate(E)]
    shapes = ["⟨.%s, %s, %s⟩" % ("ABCDEF"[q], N.side(L), N.side(R)) for q, L, R in N.s]
    sweeps = []
    for right, q, w, u, P, v, st in k.rl:
        r = root(v)
        u = "".join(map(str, u))
        x = (bool_(right), "ABCDEF"[q], N.word(w), N.word(u), P, N.word(r), len(v) // len(r), st)
        sweeps.append("⟨%s, .%s, %s, %s, %d, %s, %d, %d⟩" % x)
    cand = [lst(map(str, succ.get(i, []))) for i in list(range(len(E))) + [None]]
    o = ["set_option Elab.async false", "set_option maxRecDepth 100000", "", "namespace %s.LongKernel" % hid, "", "open TM TM.KRun TM.RT", ""]
    o.append("/-! The words. -/")
    o += ["def w%d : List Bool := %s" % (i, lst(bool_(c == "1") for c in w)) for w, i in N.w.items()]
    o += ["", "/-! The rules. -/"] + rows
    o += ["", "/-- The table. -/", "def tab : Tab St where", "  sw := " + lst(sweeps), "  shp := " + tree(shapes)]
    o += ["  tbl := " + tree(["r%d" % i for i in range(len(E))]), "  cand := " + tree(cand), "  N := %d" % len(E), ""]
    pre = "\n".join(o)
    o = ["theorem sw_ok : tab.sw.all (Sweep.ok trans) = true := by decide +kernel", ""]
    o += ["/-! Every rule holds. -/", "theorem u0 : tab.Upto trans 0 := Tab.upto_zero"]
    parts = 0
    for lo in range(0, len(E), chunk):
        hi = min(len(E), lo + chunk)
        x = (parts + 1, hi, lo, hi - lo, parts)
        o.append("theorem u%d : tab.Upto trans %d := .next (lo := %d) (n := %d) u%d sw_ok (by decide +kernel) rfl" % x)
        parts += 1
    o += ["", "/-! The run, %d uses of rules at a time. -/" % 2**j, "def s0 : RT.St := tab.start"]
    o.append("theorem h0 : tab.Reached trans .A s0 := Tab.reached_start (by decide +kernel)")
    for a in range(1, stages + 1):
        o.append("def s%d : RT.St := after%% tab.stage %d s%d" % (a, j, a - 1))
        o.append("theorem h%d : tab.Reached trans .A s%d := h%d.stage u%d %d (by decide +kernel)" % (a, a, a - 1, parts, j))

    def full(e):
        doc = """import Machine
import TM.RuleTable

/-!
# %s: no halt in the first 10^%d steps, by Lean's kernel alone

A table of %d rules, each for a whole family of tapes, is checked by the kernel (`u%d`), and then the kernel runs the table for
%s uses of rules from the blank tape (`TM/RuleTable.lean`).

Written by `tools/py/ruletable/ruletable.py --lean %s %s %d %d %d`; do not edit by hand.
-/
""" % (m, e, len(E), parts, format(stages * 2**j, ","), kind, m, tgt, uses, j)
        end = ["", "/-- **The machine does not halt in its first 10^%d steps** (kernel). -/" % e]
        end += ["theorem long_run : ∃ c, steps (10 ^ %d) init = some c := h%d.runs _ (by decide +kernel)" % (e, stages)]
        end += ["", "end %s.LongKernel" % hid, ""]
        return doc + "\n" + pre + "\n" + "\n".join(o + end)

    probe = "import Machine\nimport TM.RuleTable\n" + pre
    probe += "\ndef go : Nat → RT.St → Option RT.St\n  | 0, s => some s\n  | n + 1, s => (tab.next s).bind (go n)\n"
    probe += "#eval (go %d tab.start).map fun s => Nat.log2 (s.2.2.headD 0)\n" % (stages * 2**j)
    probe += "end %s.LongKernel\n" % hid
    return probe, full


def write(kind, m, tgt, uses, j):
    """Ask Lean how many steps the run counts, and write the file with that bound (rounded down to a multiple of 10)."""
    here = os.path.dirname(os.path.abspath(__file__))
    top = os.path.join(here, "..", "..", "..")
    d = os.path.join(top, "holdouts", m, "lean")
    hid = next(l.split()[1] for l in open(os.path.join(d, "Machine.lean")) if l.startswith("namespace"))
    probe, full = lean(m, hid, kind, tgt, uses, j)
    p = os.path.join(d, "out", "Probe.lean")
    open(p, "w").write(probe)
    lib = subprocess.run(["lean", "--print-prefix"], capture_output=True, text=True).stdout.strip() + "/lib/lean"
    env = dict(os.environ, LEAN_PATH=":".join([lib, os.path.join(top, "tools/lean/out"), os.path.join(d, "out")]))
    r = subprocess.run(["lean", p], capture_output=True, text=True, env=env).stdout
    if not r.startswith("some "):
        sys.exit("Lean's run of the table (%s) failed:\n%s" % (p, r[:3000]))
    os.remove(p)
    e = int(int(r.split()[1]) * 0.30102) // 10 * 10
    open(os.path.join(d, "LongKernel.lean"), "w").write(full(e))
    print(m, "10^%d" % e)


if __name__ == "__main__":
    sys.set_int_max_str_digits(0)
    a = sys.argv[1:]
    if a[0] == "--lean":
        write(a[1], a[2], int(a[3]), int(a[4]) if len(a) > 4 else 40000, int(a[5]) if len(a) > 5 else 9)
    else:
        kinds = [a.pop(0)[2:]] if a[0].startswith("--") else KINDS
        for kind in kinds:
            k = search(a[0], kind, int(a[1]), float(a[2]) if len(a) > 2 else 60)
            x = (a[0], kind, k.why, digits(k.n) if k.n else 0, len(getattr(k, "trace", [])), len(k.all))
            print("%s %s: %s 10^%d steps, %d uses of %d rules" % x, flush=True)
