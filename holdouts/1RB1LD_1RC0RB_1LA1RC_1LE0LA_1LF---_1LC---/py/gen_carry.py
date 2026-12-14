"""Write lean/Carry.lean: a tick whose carry ends in a cell 0 of any word (only that cell is read), for both headers
and both parities of V, proved along the symbolic run of tools/py/bbtools/symtm.py.  Used by lean/StepKit.lean.

usage: python3 gen_carry.py > ../lean/Carry.lean
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools", "py"))
from bbtools.symtm import prove

M = "1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---"
RULES = [
    ("carry0_odd", "L 0 (00001)^j 00 E> 0 110101 01 R", "L 1 (00000)^j 00 E> 0 110101 11 R",
     "A tick whose carry ends in a cell 0 of any word (header 0110101, V odd): only that cell is read."),
    ("carry0_even", "L 0 (00001)^j 00 E> 0 110101 (11)^i+1 01 R", "L 1 (00000)^j 00 E> 0 110101 (01)^i+1 11 R",
     "The same with V even (i + 1 borrows)."),
    ("carry1_odd", "L 0 (00001)^j 00 E> 0 110111 01 R", "L 1 (00000)^j 00 E> 0 110111 11 R",
     "The same for header 0110111, V odd."),
    ("carry1_even", "L 0 (00001)^j 00 E> 0 110111 (11)^i+1 01 R", "L 1 (00000)^j 00 E> 0 110111 (01)^i+1 11 R",
     "The same for header 0110111, V even."),
]
out = []
for name, s, e, doc in RULES:
    t, f = prove(M, name, s, e, doc=doc + f" `{s}` --> `{e}`", rotate=True, max_seg=30)
    out.append(t)
    print(f"-- {name}: proved", file=sys.stderr)
print("import Machine\n\n/-! Carries into a cell 0 above the up-counter, written by py/gen_carry.py (used by "
      "StepKit.lean). -/\n\nset_option maxRecDepth 8192\n\nnamespace H163594\n\nopen TM\n")
for t in out: print(t)
print("end H163594")
