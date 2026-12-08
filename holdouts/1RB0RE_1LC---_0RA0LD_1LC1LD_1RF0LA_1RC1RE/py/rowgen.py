"""Write the twin's copy of lean/Row.lean (the row rules: one cycle with any row of active walls).

usage (from the repo root):  python3 holdouts/1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE/py/rowgen.py

lean/Row.lean in this folder is written by hand.  The twin 1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC is this table with
the states renamed (A->C, B->D, C->B, D->E, E->F, F->A); the proofs only name the sweep states F and D, so its copy is
this file with `.F` -> `.A`, `.D` -> `.E` and its namespace.
"""
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "..", "lean", "Row.lean")
TWIN = os.path.join(HERE, "..", "..", "1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC", "lean", "Row.lean")


def main():
    s = open(SRC).read()
    s = re.sub(r"\.F\b", ".A_", s)
    s = re.sub(r"\.D\b", ".E", s)
    s = s.replace(".A_", ".A")
    s = s.replace("namespace H135173", "namespace H42815").replace("end H135173", "end H42815")
    s = s.replace("# One cycle with any row of walls left of the runner",
                  "# One cycle with any row of walls left of the runner (twin: written by\n"
                  "`holdouts/1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE/py/rowgen.py` from that folder's Row.lean)")
    s = s.replace("head is in F on", "head is in A (this table's F) on").replace("segment in F", "segment in A").replace("segment in D", "segment in E")
    open(TWIN, "w").write(s)
    print("wrote", os.path.normpath(TWIN))


if __name__ == "__main__":
    main()
