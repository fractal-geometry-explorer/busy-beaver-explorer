"""Rewrite ../lean/Rules.lean: rules of this machine's steady phase, proved by bbtools.symtm.

usage: python3 holdouts/MACHINE/py/rules.py        (from the repository root; then lean/check.sh)
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools", "py"))
from bbtools import symtm  # noqa: E402
from bbtools.machine import Machine  # noqa: E402

M = "1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---"
# (name, start, end, doc): rules proved by symbolic simulation, for every count and every tape around them.
CYCLES = [
    [
     "load",
     "L 011011010 (101)^y+1 (110)^x+1 E> 0 0^inf",
     "L 011011010 (101)^y (110)^x+4 E> 0 0^inf",
     "Load step of the level map, mirrored (this table is the mirror image of 1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---, state E here being C there)."
    ]
]

symtm.MAX_CARRY = 8


def main():
    m = Machine.parse(M)
    th = [symtm.prove(m, name, start, end, doc=doc, rotate=True)[0] for name, start, end, doc in CYCLES]
    lean = os.path.join(HERE, "..", "lean")
    ns = re.search(r"namespace (\w+)", open(os.path.join(lean, "Machine.lean")).read()).group(1)
    doc = (f"# {M}: proved rules\n\nThe load step of the level map, as in the mirror-image machine. Proved for every count and every tape around them by "
           "`tools/py/bbtools/symtm.py` (the folder's `py/rules.py` rewrites this file).")
    with open(os.path.join(lean, "Rules.lean"), "w") as f:
        f.write(symtm.rules_file("Machine", ns, th, doc))


if __name__ == "__main__":
    main()
