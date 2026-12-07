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

M = "1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC"
# (name, start, end, doc): rules proved by symbolic simulation, for every count and every tape around them.
CYCLES = [
    [
     "round_trip",
     "L (0111)^x+1 (01)^y+1 101 (1010)^a+1 1101 (1010)^b+1 1101 (1010)^c+1 1101 (10)^d+1 11 F> 0^inf",
     "L (0111)^x (01)^y+3 101 (1010)^a+1 1101 (1010)^b+1 1101 (1010)^c+1 1101 (10)^d+2 11 F> 0^inf",
     "Steady phase, one round trip with three markers in the middle: one 0111 unit at the left becomes two more 01 units, and the right end gains one 10."
    ]
]

symtm.MAX_CARRY = 8


def main():
    m = Machine.parse(M)
    th = [symtm.prove(m, name, start, end, doc=doc, rotate=True, count_first=True, max_seg=40)[0] for name, start, end, doc in CYCLES]
    lean = os.path.join(HERE, "..", "lean")
    ns = re.search(r"namespace (\w+)", open(os.path.join(lean, "Machine.lean")).read()).group(1)
    doc = (f"# {M}: proved rules\n\nThe round trip of the steady phase (one W becomes w w w, as the README describes). Proved for every count and every tape around them by "
           "`tools/py/bbtools/symtm.py` (the folder's `py/rules.py` rewrites this file).")
    with open(os.path.join(lean, "Rules.lean"), "w") as f:
        f.write(symtm.rules_file("Machine", ns, th, doc))


if __name__ == "__main__":
    main()
