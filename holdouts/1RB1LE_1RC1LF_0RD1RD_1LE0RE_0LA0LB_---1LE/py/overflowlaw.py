"""Generate the block lemmas of lean/OverflowLaw.lean (the overflow sweep over blocks 3w+4); paste the output above the induction."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../tools/py'))
from bbtools import symtm
from bbtools.symtm import Config
M = "1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE"
def P(name, start, end, doc):
    th, _ = symtm.prove(M, name, Config.parse(start), Config.parse(end), doc=doc, rotate=True)
    print(th); print()
P('ovf_last_zero', "L 0 1 1 C> 0^inf", "L B> 0 0 1 0 1 0^inf", "last block 2")
P('ovf_last_succ', "L 0 1 1 1 (111)^w 1 1 C> 0^inf", "L B> 0 0 1 1 0 (110)^w 1 0 1 0^inf", "last block 3w+5")
P('ovf_mid', "L 0 1 1 1 (111)^w 1 B> 0 0 1 1 0 R", "L B> 0 0 1 1 0 (110)^w 1 0 1 0 1 R", "interior block 3w+4")
P('ovf_mid_z', "L 0 1 1 1 (111)^w 1 B> 0 0 1 0 1 0^inf", "L B> 0 0 1 1 0 (110)^w 1 0 1 1 0 1 0^inf", "interior block 3w+4 after the last block 2")
P('ovf_first', "0^inf 1 1 1 (111)^w 1 B> 0 0 1 1 0 R", "0^inf E> 0 1 0 1 0 1 1 (101)^w 0 1 0 1 R", "first block")
P('ovf_first_z', "0^inf 1 1 1 (111)^w 1 B> 0 0 1 0 1 0^inf", "0^inf E> 0 1 0 1 0 1 1 (101)^w 0 1 1 0 1 0^inf", "first block after the last block 2")
P('ovf_single_zero', "0^inf 1 1 C> 0^inf", "0^inf E> 0 1 0 1 1 0 1 0^inf", "no run 4, no run 2")
P('ovf_single', "0^inf 1 1 1 (111)^w 1 1 C> 0^inf", "0^inf E> 0 1 0 1 0 1 1 (101)^w 0 1 0^inf", "no run 4: one block 3w+5")
