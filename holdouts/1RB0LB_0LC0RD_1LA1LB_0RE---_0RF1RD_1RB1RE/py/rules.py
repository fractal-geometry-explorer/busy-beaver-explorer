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
    ],
    ["sweep_k4a", "L (01)^a+2 10 (01)^b+2 0 (01)^c+2 0 (01)^d+2 0 (01)^e+2 0 F> 0^inf", "L (01)^a+1 00 (01)^b+2 0 (01)^c+3 0 (01)^d+1 0 (01)^e+4 0 F> 0^inf",
     "Sweep with four counters behind the active marker 10: a loses one, the next counters change by 0, +1, -1 and the last gains two."],
    ["sweep_k4b", "L (01)^a+2 00 (01)^b+2 0 (01)^c+2 0 (01)^d+2 0 (01)^e+2 0 F> 0^inf", "L (01)^a+2 10 (01)^b+1 0 (01)^c+3 0 (01)^d+1 0 (01)^e+4 0 F> 0^inf",
     "Sweep with four counters behind the active marker 00: b1 loses one, the next counters change by +1, -1 and the last gains two."],
    ["sweep_k6a", "L (01)^a+2 10 (01)^b+2 0 (01)^c+2 0 (01)^d+2 0 (01)^e+2 0 (01)^f+2 0 (01)^g+2 0 F> 0^inf", "L (01)^a+1 00 (01)^b+2 0 (01)^c+3 0 (01)^d+1 0 (01)^e+3 0 (01)^f+1 0 (01)^g+4 0 F> 0^inf",
     "Sweep with six counters behind the active marker 10: the inner counters alternate +1 and -1, the last gains two."]
]
symtm.MAX_CARRY = 8


def main():
    m = Machine.parse(M)
    th = [symtm.prove(m, name, start, end, doc=doc, rotate=True, count_first=True, max_seg=40)[0] for name, start, end, doc in CYCLES]
    lean = os.path.join(HERE, "..", "lean")
    ns = re.search(r"namespace (\w+)", open(os.path.join(lean, "Machine.lean")).read()).group(1)
    doc = (f"# {M}: proved rules\n\nTwo sweeps of the marker stack (the k = 2 case), which alternate. Proved for every count and every tape around them by "
           "`tools/py/bbtools/symtm.py` (the folder's `py/rules.py` rewrites this file).")
    with open(os.path.join(lean, "Rules.lean"), "w") as f:
        f.write(symtm.rules_file("Machine", ns, th, doc))


if __name__ == "__main__":
    main()
