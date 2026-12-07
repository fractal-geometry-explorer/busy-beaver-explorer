"""Writes lean/Rules.lean: the cell rules of one round trip of 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB, each proved
from a symbolic trace by bbtools.symtm.prove (Lean checks them).  usage: python3 py/gen_rules.py > lean/Rules.lean

A digit worth b + 2 is the word `0 0 1 1 (0 1 1)^(b+1)`.  Right sweep (state B): `start`, then `digitR` once per digit
(the head ends on the last cell of the digit, which is a 1); at the right end `turn`; left sweep (state D): `digitL`
once per digit but the last; `finish` at the left end."""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../tools/py"))
from bbtools.symtm import prove, rules_file

M = "1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB"
RULES = [
    ("start", "the left end: D on the first cell of `0 1 1 0 1 1` turns right, B ends on the last 1",
     "0^inf D> 0 1 1 0 1 1 R", "0^inf 0 1 0 1 1 1 B> 1 R"),
    ("digitR", "B crosses one digit `0 0 1 1 (0 1 1)^(b+1)` to the right and stops on its last cell",
     "L B> 1 0 0 1 1 (011)^b+1 R", "L 1 0 1 0 1 1 1 (101)^b B> 1 R"),
    ("turn", "the right end: B turns into D, which crosses the last digit back",
     "L 1 0 1 0 1 1 1 (101)^c B> 1 0^inf", "L 1 0 1 0 1 1 1 1 D> 0 (110)^c 1 1 0^inf"),
    ("digitL", "D crosses one digit to the left, leaving it as `0 (1 1 0)^b 1 1 0 1 1 0`",
     "L 1 0 1 0 1 1 1 (101)^b 1 0 1 0 1 1 1 1 D> 0 R", "L 1 0 1 0 1 1 1 1 D> 0 (110)^b 1 1 0 1 1 0 0 R"),
    ("finish", "the left end: D writes the new digit 2 and is back at the left end",
     "0^inf 0 1 0 1 1 1 1 0 1 0 1 1 1 1 D> 0 R", "0^inf D> 0 1 1 0 1 1 0 0 1 1 0 1 1 0 0 R"),
]
if __name__ == "__main__":
    thms = []
    for name, doc, a, b in RULES:
        txt, fin = prove(M, name, a, b, doc=doc, rotate=True)
        thms.append(txt)
    print(rules_file("Machine", "H140963", thms,
                     "# 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB: the cell rules of one round trip\n\nWritten by "
                     "`py/gen_rules.py` (`bbtools.symtm.prove`); every theorem is a chain of `rfl` steps and shift rules."),
          end="")
