"""Rule tables for long runs in Lean's kernel (tools/lean/TM/RuleTable.lean).

usage: python3 ruletable.py [--KIND] MACHINE EXPONENT [SECONDS]         how many rules and uses reach 10^EXPONENT steps
       python3 ruletable.py --lean KIND MACHINE EXPONENT [USES [J]]     write holdouts/MACHINE/lean/LongKernel.lean

KIND says what a rule is about:
  whole   the whole tape (whole.py): for machines whose tape has few runs; long sequences of rules join well
  turn    the part of the tape it reads, up to the next turn at the right end of a pass (local.py)
  sweep   the same, up to the next sweep over a run: fewer rules, more uses
  tower   rules of kind sweep, and pairs of rules joined again and again (tower.py): for counters
Without a KIND, all are tried.  The kernel runs 2^J uses of rules at a time (default 9).

Nothing here is trusted: Lean's kernel checks every rule, with the hints recorded in `ops` and `seq`, and does the run itself.
"""

import os
import subprocess
import sys
import textwrap

from local import Local
from tower import Tower
from whole import BIG, Halt, Search, Stuck, root

KINDS = ["whole", "turn", "sweep", "tower"]


def digits(n):
    return len(str(n)) - 1 if n < 10**4000 else int(n.bit_length() * 0.30103)


def search(m, kind, tgt, tm):
    """The rules, as `dict(src, F, end, dst, G, st, d, ops or seq)` with shapes (letter, left, right); the rules to try after
    each rule (None: at the start); the sweeps; the steps after each use."""
    k = Search(m) if kind == "whole" else Tower(m) if kind == "tower" else Local(m, kind == "turn")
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
    seqs = {}
    if kind == "tower":
        seqs = k.flatten(need)
        need = set(seqs)
    for l in reversed(k.all):
        if l["id"] in need:
            need |= {i for i, j in seqs.get(l["id"], l.get("seq")) or []}
    ids = sorted(need)
    new = {i: n for n, i in enumerate(ids)}
    E = []
    for i in ids:
        l = k.all[i]
        e = dict(l, src=(l["q"],) + l["P"], dst=(l["q2"],) + l["D"])
        if "seq" in l:
            e["seq"] = [(new[a], J) for a, J in seqs.get(i, l["seq"])]
        E.append(e)
    return E, {new.get(p): [new[i] for i in v] for p, v in succ.items()}, len(steps)


# ---- the table as text: numbers, a list as its length and its items (read by tools/lean/TM/RuleTableText.lean)
def lst(l):
    l = list(l)
    return [len(l)] + [x for y in l for x in (y if isinstance(y, (list, tuple)) else [y])]


def F(f):
    f = list(f)
    while len(f) > 1 and f[-1] == 0:
        f.pop()
    return lst(f)


def word(w):
    """A word as its length and the number with its cells as binary digits, the first cell lowest."""
    return [len(w), int("0" + w[::-1], 2)]


def op(o):
    if o[0] == "P":
        return [0, o[1]]
    if o[0] == "F":
        return [2 if o[1] else 1]
    if o[0] == "X":
        return [3, o[2]]
    return [5 if o[1] else 4, o[2]] + lst(word(w) + F(n) for w, n in o[3])


def shape(x):
    return [x[0]] + lst(word(w) + [int(kd)] for kd, w in x[1]) + lst(word(w) + [int(kd)] for kd, w in x[2])


def entry(l, src, dst):
    D = []
    if l["d"]:
        D = [(e // P if P and e > 0 else 0, -e // P if P and e < 0 else 0) for e, (a, P) in zip(l["d"], l["F"])]
    if "ops" in l:
        how = [0] + lst(map(op, l["ops"]))
    else:
        how = [1] + lst([a] + ([0] if J is None else F((J[0] - 1,) + tuple(J[1:]))) for a, J in l["seq"])
    G = [lst(g[: v + 2]) if D else F(g) for v, g in enumerate(l["G"])]
    return [src, int(l["end"][0]), int(l["end"][1])] + lst(l["F"]) + [dst] + lst(G) + F(l["st"]) + lst(D) + how


def lean(m, hid, kind, tgt, uses, j, chunk=50):
    """The Lean file: a text that prints log2 of the steps, and a function that gives the file for a bound."""
    k = search(m, kind, tgt, 15 if kind == "tower" else 60)
    E, succ, uses = rules(k, kind, tgt, uses)
    stages = uses // 2**j
    num = {(0, (), ()): 0}  # the shapes, numbered as they come up
    rows = []
    for l in E:
        src = num.setdefault(l["src"], len(num))
        rows.append(entry(l, src, num.setdefault(l["dst"], len(num))))
    sweeps = []
    for right, q, w, u, P, v, st in k.rl:
        r = root(v)
        u = "".join(map(str, u))
        sweeps.append([int(right), q] + word(w) + word(u) + [P] + word(r) + [len(v) // len(r), st])
    cand = [lst(succ.get(i, [])) for i in list(range(len(E))) + [None]]
    x = [0 if kind == "whole" else BIG] + lst(sweeps) + lst(map(shape, num)) + lst(rows) + lst(cand)
    text = textwrap.fill(" ".join(map(str, x)), 130, break_long_words=False)
    pre = "set_option Elab.async false\nset_option maxRecDepth 100000\n\nnamespace %s.LongKernel\n\n" % hid
    pre += "open TM TM.KRun TM.RT\n\nderiving instance Lean.ToExpr for St\n\n"
    pre += "def st : Nat → St\n  | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F\n\n"
    pre += '/-- The table, as `readTab` reads it. -/\ndef text : String := "%s"\n\ndef tabC : Tab St := readTab st text\n' % text
    o = ["", "/-- The table for the kernel. -/", "noncomputable def tab : Tab St := lit% tabC", ""]
    o += ["theorem sw_ok : tab.sw.all (Sweep.ok trans) = true := by decide +kernel", ""]
    o += ["/-! Every rule holds. -/", "theorem u0 : tab.Upto trans 0 := Tab.upto_zero"]
    parts = 0
    for lo in range(0, len(E), chunk):
        hi = min(len(E), lo + chunk)
        x = (parts + 1, hi, lo, hi - lo, parts)
        o.append("theorem u%d : tab.Upto trans %d := .next (lo := %d) (n := %d) u%d sw_ok (by decide +kernel) rfl" % x)
        parts += 1
    o += ["", "/-! The run, %d uses of rules at a time. -/" % 2**j, "noncomputable def s0 : RT.St := tab.start"]
    o.append("theorem h0 : tab.Reached trans .A s0 := Tab.reached_start (by decide +kernel)")
    for a in range(1, stages + 1):
        o.append("noncomputable def s%d : RT.St := lit%% tabC.after %d" % (a, a * 2**j))
        o.append("theorem h%d : tab.Reached trans .A s%d := h%d.stage u%d %d (by decide +kernel)" % (a, a, a - 1, parts, j))

    def full(e):
        doc = """import Machine
import TM.RuleTableText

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
        return doc + "\n" + pre + "\n".join(o + end)

    probe = "import Machine\nimport TM.RuleTableText\n" + pre
    probe += "#eval Nat.log2 ((tabC.after %d).2.2.headD 0)\nend %s.LongKernel\n" % (stages * 2**j, hid)
    print("%d rules, %d uses, %d kB" % (len(E), stages * 2**j, len(probe) // 1000), flush=True)
    return probe, full


def write(kind, m, tgt, uses, j):
    """Ask Lean how many steps the run counts, and write the file with that bound."""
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
    if not r.strip().isdigit():
        sys.exit("Lean's run of the table (%s) failed:\n%s" % (p, r[:3000]))
    os.remove(p)
    e = int(int(r) * 0.30102)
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
