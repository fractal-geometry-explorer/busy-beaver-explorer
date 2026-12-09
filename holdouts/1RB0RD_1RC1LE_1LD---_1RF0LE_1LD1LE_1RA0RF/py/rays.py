"""The ray rules of this machine, proved in Lean from symbolic runs (`tools/py/bbtools/symtm.py`).

usage: python3 holdouts/<M>/py/rays.py        writes holdouts/<M>/lean/Rays.lean (checked by lean/check.sh)

The same script sits in the folders of 1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD and
1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF and picks its machine from the folder name.  Both machines are, up to a
renaming of the states, the table of 1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC (call it M, decoded 9 December
2026 as a ray among mirror walls): 1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF *is* M's table (rename M's A..F to
B,C,D,E,F,A), started in M's state F; 1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD is M's table with C and D swapped
and one transition changed (M's B0 = 1LC becomes 1RD).  So the ray rules are M's, stated here in each machine's own
state names: the flights, the wall rules (a wall is two equal neighbouring cells; the ray goes through it or turns
back, according to the wall and the phase in which it meets it), the turn at the right end of the tape (blank), how
the halting transition is entered, and the two halting patterns.  Every rule is a finite symbolic run, proved by
`rfl` steps, `TM.cross_r`/`TM.cross_l` and `omega`, checked by Lean's kernel.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools", "py"))
from bbtools.machine import Machine, STATES  # noqa: E402
from bbtools.symtm import Config, prove, rules_file, run  # noqa: E402

MACHINES = {
    # real machine: (namespace, renaming M-state -> real state)
    "1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD": ("H78071", dict(A="A", B="B", C="D", D="C", E="E", F="F")),
    "1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF": ("H173888", dict(A="B", B="C", C="D", D="E", E="F", F="A")),
}
M = os.path.basename(os.path.dirname(HERE))
if M not in MACHINES:
    M = sys.argv[1]
NS, P = MACHINES[M]


def ren(cfg_text):
    """Rename the state letter in a config text written with M's names (`X>` tokens)."""
    out = []
    for tok in cfg_text.split(" "):
        if tok.endswith(">") and len(tok) == 2:
            tok = P[tok[0]] + ">"
        out.append(tok)
    return " ".join(out)


FLY_R = {(P["E"], 1), (P["E"], 0), (P["F"], 1), (P["C"], 0)}
FLY_L = {(P["D"], 0), (P["C"], 1)}

FLIGHTS = [
    (f'fly_right_{P["E"]}', 'L E> (1010)^n R', 'L (0101)^n E> R',
     f'Going right from {P["E"]} on a 1: each `1010` becomes `0101` in four steps ({P["E"]}, {P["E"]}, {P["F"]}, '
     f'{P["C"]}), back in {P["E"]}.'),
    (f'fly_right_{P["F"]}', 'L F> (1010)^n R', 'L (0101)^n F> R',
     f'Going right from {P["F"]} on a 1: each `1010` becomes `0101` in four steps, back in {P["F"]}.'),
    ('fly_left', 'L (01)^n D> 0 R', 'L D> 0 (01)^n R',
     f'Going left from {P["D"]} on a 0 with `1` on its left: each `01` on the left is complemented in two steps '
     f'({P["D"]} on a 0, {P["C"]} on a 1), back in {P["D"]}.'),
]

WALLS = ["11", "00", "111", "000", "1111", "0000", "11111"]


def alt_before(first, k):
    out, b = [], 1 - int(first)
    for _ in range(k):
        out.append(b)
        b = 1 - b
    return "".join(map(str, reversed(out)))


def alt_after(last, k):
    out, b = [], 1 - int(last)
    for _ in range(k):
        out.append(b)
        b = 1 - b
    return "".join(map(str, out))


def run_until_fly(m, start, lo_cell, hi_cell, max_moves=300):
    """Run from `start` until the head has touched cells lo_cell..hi_cell and left them by two cells in a flying
    state; returns (final config, 'R' or 'L') or raises on a halt."""
    c = Config.parse(start)
    seen = {"touched": False}

    def stop(cfg):
        pos = len(cfg.left) - 1
        cell = cfg.right[0] if cfg.right and isinstance(cfg.right[0], int) else None
        if lo_cell - 1 <= pos <= hi_cell + 1:
            seen["touched"] = True
        if not seen["touched"] or cell is None:
            return False
        st = STATES[cfg.state]
        if pos >= hi_cell + 3 and (st, cell) in FLY_R:
            seen["out"] = "R"
            return True
        if pos <= lo_cell - 3 and (st, cell) in FLY_L:
            seen["out"] = "L"
            return True
        return False

    fin = run(m, c, stop, max_moves=max_moves, cross=False)
    return fin, seen["out"]


def wall_rule(m, wall, approach):
    """`approach`: M's name of the state in which a rightward ray reads the wall's first cell (E or F for a 1, E or
    C for a 0), or "left" for the leftward ray."""
    pre, post = alt_before(wall[0], 12), alt_after(wall[-1], 12)
    if approach != "left":
        start = f"L {P[approach]}> {' '.join(pre + wall + post)} R"
    else:
        i = max(j for j in range(len(post)) if post[j] == "0")
        left, right = pre + wall + post[:i], post[i:]
        start = f"L {' '.join(left)} {P['D']}> {' '.join(right)} R"
    try:
        fin, out = run_until_fly(m, start, len(pre), len(pre) + len(wall) - 1)
    except Exception as e:  # a halt
        return ("halt", wall, approach, str(e))
    if approach != "left":
        what = "goes through" if out == "R" else "turns back"
        doc = (f"The wall `{wall}` met by the rightward ray reading its first cell in {P[approach]}: the ray {what}.")
    else:
        what = "goes through" if out == "L" else "turns back"
        doc = f"The wall `{wall}` met by the leftward ray: the ray {what}."
    return (f"wall_{wall}_{P[approach] if approach != 'left' else 'left'}", start, repr(fin), doc, out, fin.steps)


def right_end_rule(m, approach, k):
    """The rightward ray reaching the blank part of the tape: approach = M's name of the state in which it reads
    the first blank cell (E: after a 1 in phase E@1->E@0; C: phase C@0; F on a 0 is not a flight state); k = the
    cell before the blank, alternating cells before it."""
    pre = alt_before("0" if approach in ("E", "C") else "1", 12)
    start = f"L {' '.join(pre)} {P[approach]}> 0^inf"
    c = Config.parse(start)
    n0 = len(pre)

    def stop(cfg):
        pos = len(cfg.left) - 1
        cell = cfg.right[0] if cfg.right and isinstance(cfg.right[0], int) else None
        st = STATES[cfg.state]
        return pos <= n0 - 3 and cell is not None and (st, cell) in FLY_L

    fin = run(m, c, stop, max_moves=300, cross=False)
    return (f"right_end_{P[approach]}", start, repr(fin),
            f"The rightward ray reaching the blank part of the tape, reading the first blank cell in {P[approach]}: "
            f"it turns back and flies left.", fin.steps)


def main():
    m = Machine.parse(M)
    thms = []
    for name, a, b, doc in FLIGHTS:
        thms.append(prove(M, name, ren(a), ren(b), doc=doc, count_first=True, max_seg=20)[0])
    halts, table = [], []
    for w in WALLS:
        for ap in (("E", "F") if w[0] == "1" else ("E", "C")) + ("left",):
            r = wall_rule(m, w, ap)
            if r[0] == "halt":
                halts.append(r)
                table.append((w, ap, "HALT"))
                continue
            name, a, b, doc = r[:4]
            table.append((w, ap, ("through" if (r[4] == "R") == (ap != "left") else "back") + f" ({r[5]} steps)"))
            thms.append(prove(M, name, a, b, doc=doc, count_first=True, max_seg=20)[0])
    for ap in ("E", "C"):
        name, a, b, doc, n = right_end_rule(m, ap, 12)
        table.append(("blank", ap, f"back ({n} steps)"))
        thms.append(prove(M, name, a, b, doc=doc, count_first=True, max_seg=20)[0])
    for w, ap, res in table:
        print(f"{w:6} {P[ap] if ap != 'left' else 'left':5} {res}")
    A, B, C, E, F = P["A"], P["B"], P["C"], P["E"], P["F"]
    halt_sym = [k for k, v in P.items() if v == B][0]
    thms.append(f"""/-- {B} is entered only from {A} reading 0. -/
theorem enter_{B} (c c' : Config) (h : step c = some c') (h{B} : c'.st = .{B}) : c.st = .{A} ∧ c.r 0 = false := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases hr : r 0 <;> simp_all [step, TM.step, trans] <;> (subst h; simp_all)
""")
    thms.append(f"""/-- {A} is entered only from {F} reading 0. -/
theorem enter_{A} (c c' : Config) (h : step c = some c') (h{A} : c'.st = .{A}) : c.st = .{F} ∧ c.r 0 = false := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases hr : r 0 <;> simp_all [step, TM.step, trans] <;> (subst h; simp_all)
""")
    thms.append(f"""/-- A rightward ray in phase {E} ({E} on the first 0) meeting `0001` halts: {E}, {F} and {A} each write 1 and
move right, and {B} reads the 1. -/
theorem halt_000 (L R : Tape) :
    ∃ c, steps 3 ⟨L, cons false (cons false (cons false (cons true R))), .{E}⟩ = some c ∧ step c = none :=
  ⟨_, rfl, rfl⟩
""")
    thms.append(f"""/-- A rightward ray in phase {C} ({C} on the first 0) meeting `00001` halts: {C}, {E}, {F}, {A} each write 1
and move right, and {B} reads the 1. -/
theorem halt_0000 (L R : Tape) :
    ∃ c, steps 4 ⟨L, cons false (cons false (cons false (cons false (cons true R)))), .{C}⟩ = some c ∧ step c = none :=
  ⟨_, rfl, rfl⟩
""")
    assert halt_sym == "B"
    REL = (" with one transition changed (M's B0 = 1LC, which would be 1LD here; this machine has B0 = 1RC)"
           if M.startswith("1RB1LC") else " itself; the run from blank tape starts in M's state F")
    doc = f"""# The ray rules of {M}

Up to the renaming M → this machine {', '.join(f'{k}→{v}' for k, v in P.items())}, this is the table of
1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC (M){REL}.
The tape alternates `1010` except at *walls*, two equal neighbouring cells.  The head is a ray between the walls:
going right it crosses alternating tape in the cycle {E}@1, {E}@0, {F}@1, {C}@0 (`fly_right_{E}`, `fly_right_{F}`), going
left in the cycle {P['D']}@0, {C}@1 (`fly_left`); both complement what they cross.  At a wall the ray goes through or
turns back according to the wall and its phase (the `wall_*` rules; each a finite run, the rest of the tape
unknown).  At the blank right end it turns back (`right_end_*`).  Halting: only {B} on 1 halts; {B} is entered only from
{A} on 0, {A} only from {F} on 0 (`enter_{B}`, `enter_{A}`), so a halt is a rightward ray meeting `0001` in phase {E}
(`halt_000`) or `00001` in phase {C} (`halt_0000`).

Generated by `py/rays.py` from symbolic runs (`tools/py/bbtools/symtm.py`); every proof is `rfl` steps, the crossing
lemmas `TM.cross_r`/`TM.cross_l` and `omega`, checked by Lean's kernel."""
    with open(os.path.join(HERE, "..", "lean", "Rays.lean"), "w") as f:
        f.write(rules_file("Machine", NS, thms, doc))


if __name__ == "__main__":
    main()
