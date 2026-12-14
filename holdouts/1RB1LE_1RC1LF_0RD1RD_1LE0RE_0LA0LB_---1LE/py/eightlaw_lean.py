"""Generate the sweep lemmas of lean/EightLaw.lean (14 December 2026): two or three blocks of a single 1 (timers of
-1, from a run 8 or 10 at an overflow) together with the block 3w+4 on their left.  Unlike a single block 1
(py/sixlaw_lean.py), the sweep turns right again into the part already swept and rewrites its start
(110)^V 1 0 1 Z, so each lemma comes in a V = 0 and a V = v + 1 form; Z is any tape.  Paste the output into
lean/EightLaw.lean.

With the argument 45 it prints the lemmas for four and five blocks 1 (runs 12 and 14) instead.  Those sweeps do
not stop at the start of the swept part: after the merge they lower its first run by one and, if that run is
even, scan on to the first odd run like a round (`scan_law`) and come back (`Fwd`/`Ret` lemmas, joined by the
round law in Lean); if the swept part has no odd run the machine halts.  `Odd` is the case where the lowered run
is odd, `S` the case where it is a run 1 (swept part starting with runs 2).
"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../tools/py'))
from bbtools import symtm
from bbtools.symtm import Config
M = "1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE"
P2 = "1 0 1 1 0 1 1 0 1 0 1 1"
P3 = "1 0 1 1 0 1 1 0 1 1 0 1 1 1"
Z2 = "1 0 1 1 0 1 1 0 1 1 0 1 0^inf"
Z3 = "1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 0^inf"
# four and five blocks 1: the part after (110)^w at the stop, and the left side Lx after the forward scan
Q = {4: "1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 0", 5: "1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1"}
LX = {4: "1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 0", 5: "1 0 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 0"}
RET0 = {4: "1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 0 1 1 0 R", 5: "1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 1 0 R"}
RETS = {4: "1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 0 1 0 (10)^i 1 1 0 R", 5: "1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 (10)^i 1 1 0 R"}
ZZ = {4: "1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 0^inf", 5: "1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 0^inf"}

def gen45():
    for m, nm in [(4, 'four'), (5, 'five')]:
        ones = "1 0 " * (m - 1) + "1"
        for pos, left, lft, out in [('mid', "L 0 1 1 1 (111)^w 1 0 ", "L 0 1 1 1 (111)^w ", "L B> 0 0 1 1 0 (110)^w "),
                                    ('first', "0^inf 1 1 1 (111)^w 1 0 ", "0^inf 1 1 1 (111)^w ",
                                     "0^inf E> 0 1 0 1 0 1 (110)^w ")]:
            st = left + ones + " B> "
            what = f"{m} blocks 1 and the {'inner' if pos == 'mid' else 'first'} block 3w+4 on their left"
            P(f'{nm}_{pos}S', st + "0 0 1 1 0 (110)^v+1 1 0 1 Z", out + Q[m] + " 1 (110)^v 1 1 Z",
              what + ", swept part starting (110)^(v+1) 1 0 1")
            P(f'{nm}_{pos}Z', st + "0 0 1 0 1 0^inf", out + ZZ[m], what + ", after the last block 2")
            P(f'{nm}_{pos}Odd', st + "0 0 1 1 0 1 0 1 (11)^i 0 R", out + Q[m] + " (10)^i 1 R",
              what + ", swept part starting 1 0 1 (11)^i 0: an odd run")
            P(f'{nm}_{pos}Fwd0', st + "0 0 1 1 0 1 0 1 1 0 R", lft + LX[m] + " 1 1 C> R",
              what + ", swept part starting 1 0 1 1 0: on to the next run")
            P(f'{nm}_{pos}FwdS', st + "0 0 1 1 0 1 0 1 1 (11)^i+1 0 R", lft + LX[m] + " (10)^i 1 0 1 1 C> R",
              what + ", swept part starting 1 0 1 1 (11)^(i+1) 0: on to the next run")
            P(f'{nm}_{pos}Ret0', lft + LX[m] + " 1 1 E> 1 R", out + RET0[m], what + ": back from the scan")
            P(f'{nm}_{pos}RetS', lft + LX[m] + " (10)^i 1 0 1 1 E> 1 R", out + RETS[m], what + ": back from the scan")

def P(name, start, end, doc):
    th, _ = symtm.prove(M, name, Config.parse(start), Config.parse(end), doc=doc, rotate=True)
    print(th); print()
if len(sys.argv) > 1 and sys.argv[1] == '45':
    gen45()
    sys.exit()
for m, nm, PM, ZM in [(2, 'two', P2, Z2), (3, 'three', P3, Z3)]:
    ones = "1 0 " * (m - 1) + "1"
    mid = "L 0 1 1 1 (111)^w 1 0 " + ones + " B> "
    fst = "0^inf 1 1 1 (111)^w 1 0 " + ones + " B> "
    what = f"{m} blocks 1 and the %s block 3w+4 on their left"
    P(f'{nm}_mid0', mid + "0 0 1 1 0 1 0 1 Z", "L B> 0 0 1 1 0 (110)^w " + PM + " Z",
      (what % 'inner') + ", swept part starting 1 0 1")
    P(f'{nm}_midS', mid + "0 0 1 1 0 (110)^v+1 1 0 1 Z", "L B> 0 0 1 1 0 (110)^w " + PM + " 0 (110)^v 1 1 Z",
      (what % 'inner') + ", swept part starting (110)^(v+1) 1 0 1")
    P(f'{nm}_midZ', mid + "0 0 1 0 1 0^inf", "L B> 0 0 1 1 0 (110)^w " + ZM,
      (what % 'inner') + ", after the last block 2")
    P(f'{nm}_first0', fst + "0 0 1 1 0 1 0 1 Z", "0^inf E> 0 1 0 1 0 1 (110)^w " + PM + " Z",
      (what % 'first') + ", swept part starting 1 0 1")
    P(f'{nm}_firstS', fst + "0 0 1 1 0 (110)^v+1 1 0 1 Z", "0^inf E> 0 1 0 1 0 1 (110)^w " + PM + " 0 (110)^v 1 1 Z",
      (what % 'first') + ", swept part starting (110)^(v+1) 1 0 1")
    P(f'{nm}_firstZ', fst + "0 0 1 0 1 0^inf", "0^inf E> 0 1 0 1 0 1 (110)^w " + ZM,
      (what % 'first') + ", after the last block 2")
