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

M = "1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA"
# (name, start, end, doc): rules proved by symbolic simulation, for every count and every tape around them.
CYCLES = [
    ["block_A", "L 1 (111111)^j 0 0 A> 1 0 R", "L A> 1 0 1 1 0 (101010)^j R",
     "A going left over one block 1^(6j+1) 00 of level j rewrites it as 110 (10)^(3j); the word 10 next to the head travels along."],
    ["block_C", "L 1 C> 1 1 0 (101010)^j R", "L 0 0 1 (111111)^j 1 C> R",
     "C going right over one unit 110 (10)^(3j) rewrites it back as 00 1^(6j+1) (the same block, one cell further on); the 1 left of the head travels along."],
]

symtm.MAX_CARRY = 8


def main():
    m = Machine.parse(M)
    th = [symtm.prove(m, name, start, end, doc=doc, rotate=True, count_first=True, max_seg=40)[0] for name, start, end, doc in CYCLES]
    lean = os.path.join(HERE, "..", "lean")
    ns = re.search(r"namespace (\w+)", open(os.path.join(lean, "Machine.lean")).read()).group(1)
    doc = (f"# {M}: proved rules\n\nThe two block rewrites of a level: A going left turns each block `1^(6j+1) 00` into `110 (10)^(3j)`, C going right turns it back. Proved for every count and every tape around them by "
           "`tools/py/bbtools/symtm.py` (the folder's `py/rules.py` rewrites this file).")
    with open(os.path.join(lean, "Rules.lean"), "w") as f:
        f.write(symtm.rules_file("Machine", ns, th, doc))


if __name__ == "__main__":
    main()
