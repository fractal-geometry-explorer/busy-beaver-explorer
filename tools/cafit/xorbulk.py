"""Lean proof that the round trip of a rule-102 bouncer is a prefix XOR on 4-cell letters (the bulk of a CA-fit hit).

The CA fits (`cafit.py`, `holdouts/recent-proofs/followup/ca-fits.md`) found the same backward rule, radius 2 and
seven windows, on several sweeping machines: on the letters s = `0111`, c = `1111` one round trip replaces the letter
word by its running XOR.  For 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB--- this was proved by hand (`lean/Sweep.lean`,
`lean/Bulk.lean` in its folder).  This script does the same for any machine whose sweeps follow the same three macro
rules, under its own state names:

    group_even:  L x> 1 (0101)^n 0 0 0 R          ->  L (0111)^n 0 1 1 1 y> R           (a group read at even parity)
    group_odd:   L 0 1 1 1 y> 1 (0101)^n 0 0 0 R  ->  L 1 1 (1111)^n 1 1 0 1 1 1 x> R   (odd parity: the s behind becomes c)
    block_left:  L 0 1 1 1 (1111)^n z> 0 R        ->  L z> 0 0 0 1 0 (1010)^n R         (leftward sweep, one block)

It finds the states x, y, z by symbolic runs (`tools/py/bbtools/symtm.py`), proves the three rules along the run
(`lean/Sweep.lean`, step counts as the run finds them) and writes `lean/Bulk.lean` from the template
`xorbulk_Bulk.lean.tmpl`: the leftward sweep over any list of blocks, the rightward sweep over any list of group
pairs, and the theorem that what the rightward sweep writes is the prefix XOR of the letter word it read.

usage (from the repository root):  python3 tools/cafit/xorbulk.py MACHINE ...
(writes holdouts/MACHINE/lean/Sweep.lean and Bulk.lean, and adds them to holdouts/MACHINE/lean/check.sh)
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "tools", "py"))
import bbtools.symtm as symtm  # noqa: E402
from bbtools.machine import Machine  # noqa: E402
from bbtools.symtm import Config, NeedSplit, TouchContext, prove, rules_file, step, try_cross, try_rotate  # noqa: E402

PATTERNS = [
    ("group_even", "L {x}> 1 (0101)^n 0 0 0 R", "L (0111)^n 0 1 1 1 {y}> R",
     "Rightward sweep, a group read at even parity: G_n becomes (0111)^(n+1) and the head goes on in {y}."),
    ("group_odd", "L 0 1 1 1 {y}> 1 (0101)^n 0 0 0 R", "L 1 1 (1111)^n 1 1 0 1 1 1 {x}> R",
     "Rightward sweep, a group read at odd parity: the 0 four cells back becomes 1, G_n becomes (1111)^n 0111, "
     "and the head goes on in {x}."),
    ("block_left", "L 0 1 1 1 (1111)^n {z}> 0 R", "L {z}> 0 0 0 1 0 (1010)^n R",
     "Leftward sweep: a block 0 1^(4n+3) becomes 0 0 0 1 (01)^(2n), the 000 and G_n of the next rightward sweep."),
]


def run_to_edge(machine, start, max_moves=20000):
    """The configuration the symbolic run reaches from `start` just before it would need an unknown cell."""
    m = Machine.parse(machine)
    c = Config.parse(start)
    for _ in range(max_moves):
        last = c.copy()
        try:
            if try_cross(m, c) is None:
                c2 = c.copy()
                if try_rotate(c2) is not None and try_cross(m, c2) is not None:
                    c = c2
                    continue
                step(m, c)
        except (TouchContext, NeedSplit):
            return last
    return None


def same(a, b):
    return a is not None and " ".join(str(a).split()) == " ".join(b.split())


def find_states(machine):
    """(x, y, z) for which the symbolic runs end as the three patterns say, or None."""
    for x in "ABCDEF":
        for y in "ABCDEF":
            if not same(run_to_edge(machine, PATTERNS[0][1].format(x=x, y=y)), PATTERNS[0][2].format(x=x, y=y)):
                continue
            if not same(run_to_edge(machine, PATTERNS[1][1].format(x=x, y=y)), PATTERNS[1][2].format(x=x, y=y)):
                continue
            for z in "ABCDEF":
                if same(run_to_edge(machine, PATTERNS[2][1].format(z=z)), PATTERNS[2][2].format(z=z)):
                    return x, y, z
    return None


def lin_cost(thm):
    """(a, b) of the step count `a * n + b` in the theorem statement."""
    m = re.search(r"steps \((\d+) \* n \+ (\d+)\) ⟨", thm)
    return int(m.group(1)), int(m.group(2))


def generate(machine):
    folder = os.path.join(ROOT, "holdouts", machine, "lean")
    ns = re.search(r"^namespace (\S+)", open(os.path.join(folder, "Machine.lean")).read(), re.M).group(1)
    st = find_states(machine)
    if st is None:
        raise SystemExit(f"{machine}: the three sweep patterns do not hold under any state names")
    x, y, z = st
    symtm.MAX_CARRY = 3
    ths, costs = [], []
    for name, start, end, text in PATTERNS:
        a, b = start.format(x=x, y=y, z=z), end.format(x=x, y=y, z=z)
        th = prove(machine, name, a, b, doc=f"{text.format(x=x, y=y, z=z)}  `{a}` to `{b}`.", rotate=True,
                   count_first=True, max_seg=200)[0]
        costs.append(lin_cost(th))
        ths.append("set_option maxRecDepth 100000 in\n" + th)
    sweep = rules_file("Machine", ns, ths, f"Macro rules of the round trip of {machine} (states {x}, {y} on the "
                       f"rightward sweep, {z} on the leftward one), generated by `tools/cafit/xorbulk.py`; "
                       "do not edit by hand.")
    with open(os.path.join(folder, "Sweep.lean"), "w") as fh:
        fh.write(sweep)
    tmpl = open(os.path.join(HERE, "xorbulk_Bulk.lean.tmpl")).read()
    (e1, e0), (a1, a0), (b1, b0) = costs
    with open(os.path.join(folder, "Bulk.lean"), "w") as fh:
        fh.write(tmpl.format(NS=ns, M=machine, X=x, Y=y, Z=z, E1=e1, E0=e0, A1=a1, A0=a0, B1=b1, B0=b0))
    chk = os.path.join(folder, "check.sh")
    text = open(chk).read()
    for f in ("Sweep.lean", "Bulk.lean"):
        if f not in text.split():
            text = re.sub(r"(tools/lean/check\.sh \. [^\n]*)", lambda mm: mm.group(1) + " " + f, text, count=1)
    with open(chk, "w") as fh:
        fh.write(text)
    print(f"{machine}: states {x} {y} {z}, costs {costs}")


if __name__ == "__main__":
    for mach in sys.argv[1:]:
        generate(mach)
