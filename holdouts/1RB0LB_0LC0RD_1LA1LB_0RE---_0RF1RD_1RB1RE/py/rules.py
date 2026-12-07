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

M = "1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE"
# (name, start, end, doc): rules proved by symbolic simulation, for every count and every tape around them.
CYCLES = [
    [
     "sweep_k2a",
     "L (01)^a+1 10 (01)^b+1 0 (01)^c+1 0 F> 0^inf",
     "L (01)^a 00 (01)^b+1 0 (01)^c+3 0 F> 0^inf",
     "Marker-stack sweep with marker 10 active and two counters behind it: a loses one, the marker turns to 00, the last counter gains two."
    ],
    [
     "sweep_k2b",
     "L (01)^a+1 00 (01)^b+1 0 (01)^c+1 0 F> 0^inf",
     "L (01)^a+1 10 (01)^b 0 (01)^c+3 0 F> 0^inf",
     "Marker-stack sweep with marker 00 active: b1 loses one, the marker turns back to 10, the last counter gains two."
    ]
]

symtm.MAX_CARRY = 8


def main():
    m = Machine.parse(M)
    th = [symtm.prove(m, name, start, end, doc=doc, rotate=True)[0] for name, start, end, doc in CYCLES]
    lean = os.path.join(HERE, "..", "lean")
    ns = re.search(r"namespace (\w+)", open(os.path.join(lean, "Machine.lean")).read()).group(1)
    doc = (f"# {M}: proved rules\n\nTwo sweeps of the marker stack (the k = 2 case), which alternate. Proved for every count and every tape around them by "
           "`tools/py/bbtools/symtm.py` (the folder's `py/rules.py` rewrites this file).")
    with open(os.path.join(lean, "Rules.lean"), "w") as f:
        f.write(symtm.rules_file("Machine", ns, th, doc))


if __name__ == "__main__":
    main()
