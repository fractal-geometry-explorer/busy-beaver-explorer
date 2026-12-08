"""Generate the sweep lemmas of lean/SixLaw.lean: a block of a single 1 (a timer of -1, from a run 6 at an
overflow) together with the block 3w+4 on its left.  Paste the output into lean/SixLaw.lean."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../tools/py'))
from bbtools import symtm
from bbtools.symtm import Config
M = "1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE"
def P(name, start, end, doc):
    th, _ = symtm.prove(M, name, Config.parse(start), Config.parse(end), doc=doc, rotate=True)
    print(th); print()
P('one_mid', "L 0 1 1 1 (111)^w 1 0 1 B> 0 0 1 1 0 R", "L B> 0 0 1 1 0 (110)^w 1 0 1 1 0 1 1 R",
  "a block 1 and the inner block 3w+4 on its left")
P('one_mid_z', "L 0 1 1 1 (111)^w 1 0 1 B> 0 0 1 0 1 0^inf", "L B> 0 0 1 1 0 (110)^w 1 0 1 1 0 1 1 0 1 0^inf",
  "a block 1 and the inner block 3w+4 on its left, after the last block 2")
P('one_first', "0^inf 1 1 1 (111)^w 1 0 1 B> 0 0 1 1 0 R", "0^inf E> 0 1 0 1 0 1 (110)^w 1 0 1 1 0 1 1 R",
  "a block 1 and the first block 3w+4 on its left")
P('one_first_z', "0^inf 1 1 1 (111)^w 1 0 1 B> 0 0 1 0 1 0^inf", "0^inf E> 0 1 0 1 0 1 (110)^w 1 0 1 1 0 1 1 0 1 0^inf",
  "a block 1 and the first block 3w+4 on its left, after the last block 2")
