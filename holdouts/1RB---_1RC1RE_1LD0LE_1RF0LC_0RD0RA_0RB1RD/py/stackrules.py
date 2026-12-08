"""Generate lean/StackRules.lean: the moves of the stack map of 1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD, written for
its table in the naming of 1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC--- (lean/Table.lean, namespace H47099), each proved
along a symbolic run (tools/deepmind/dmproof.py `prove_any`: single steps by `rfl`, shift rules by `TM.cross_r` and
`TM.cross_l`).  Lean, not this script, is the judge.

usage: python3 py/stackrules.py > lean/StackRules.lean

Between events the head is in state C at the right end, and the tape left of it is a stack of levels
`... [1^n2 (01)^m2 0] 1^n1 (01)^m1 C>` (Stack.lean).  X, Z are any tape on the left, Q any tape on the right:

* `trip`, `zero`: level 1 has n1 >= 3, or n1 = 0 (it is rebuilt from its units; X is the level above, which loses a
  unit or merges into the new run);
* a carry (n1 = 2): `start1` turns the head round into the left-going *descent*; `desc` crosses one run `0 1 1` and the
  units of the next level, leaving a *region* `1 0 1 0 0 (10)^b` behind on the right; the descent stops at the first
  run that is not two ones: `botT` (three or more ones: a trip of that level) or `botZ` (no ones: that level is rebuilt
  from its units); the head then returns to the right over the regions, `ret` rebuilding each level of two ones, and
  `fin` (`fin0` without one) rebuilds level 1 and ends at the right end in state C.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "tools", "py"))
sys.path.insert(0, os.path.join(ROOT, "tools", "deepmind"))
import dmproof  # noqa: E402
from bbtools.symtm import rules_file  # noqa: E402

M = "1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---"

RULES = [
    ("s_trip", "X 1 1 1 (01)^m+1 C> 0^inf", "X (01)^m+6 C> 0^inf",
     "Level 1 with three or more ones: three ones become five more units."),
    ("s_zero", "X 0 (01)^m+4 C> 0^inf", "X 1 1 (11)^m+3 1 1 1 1 1 1 0 1 0 1 0 1 C> 0^inf",
     "Level 1 without ones: its M = m + 4 units become 2M + 6 ones (joined to whatever X ends with) and three units."),
    ("s_start1", "X 0 1 1 (01)^a+7 C> 0^inf", "X 0 1 1 0 A> 1 (10)^a+6 1 0 1 0 1 0 1 0^inf",
     "Level 1 with two ones: the head turns and starts the descent."),
    ("s_desc", "X (01)^c 0 1 1 0 A> 1 (10)^b+1 Q", "X 0 A> 1 (10)^c 1 0 1 0 0 (10)^b Q",
     "The descent crosses a run of two ones and the c units left of it, leaving a region behind."),
    ("s_botT", "X 0 (1)^n 1 1 1 0 A> 1 (10)^c 1 0 1 0 0 (10)^b+4 Q", "X 0 (1)^n (01)^c+7 0 (11)^b+1 1 B> Q",
     "The descent meets a run of n + 3 ones: that level makes a trip, and the head returns over the last region."),
    ("s_botZ", "X 0 0 A> 1 (10)^c 1 0 1 0 0 (10)^b+5 Q", "X 1 1 (11)^c 1 1 (01)^6 0 (11)^b 1 B> Q",
     "The descent meets an empty run: that level's c units become 2c + 4 ones and six units."),
    ("s_ret", "Z 1 B> 1 0 1 0 0 (10)^b+5 Q", "Z 1 1 (01)^6 0 (11)^b 1 B> Q",
     "The return over a region: the level above it gets its last one and six units."),
    ("s_fin", "Z 1 B> 1 0 1 0 0 (10)^b+5 1 0 1 0 1 0 1 0^inf",
     "Z 1 1 (01)^6 0 (11)^b 1 1 1 1 1 1 (01)^3 C> 0^inf",
     "The return over the region of level 1: level 1 gets 2b + 6 ones and three units; the carry is over."),
    ("s_fin0", "Z 1 B> 1 0 1 0 1 0 1 0^inf", "Z 1 1 1 1 1 1 (01)^3 C> 0^inf",
     "The return when the bottom was level 2: level 1 gets five more ones and three units."),
]


def main():
    ths = [dmproof.prove_any(M, name, a, b, doc)[0] for name, a, b, doc in RULES]
    out = rules_file("Table", "H47099", ths, "The moves of the stack map (see `py/stackrules.py`), generated; do not "
                     "edit by hand.")
    sys.stdout.write(out)


if __name__ == "__main__":
    main()
