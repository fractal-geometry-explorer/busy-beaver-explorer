"""Generate the sweep lemmas of lean/EightLaw.lean (14 December 2026): two or three blocks of a single 1 (timers of
-1, from a run 8 or 10 at an overflow) together with the block 3w+4 on their left.  Unlike a single block 1
(py/sixlaw_lean.py), the sweep turns right again into the part already swept and rewrites its start
(110)^V 1 0 1 Z, so each lemma comes in a V = 0 and a V = v + 1 form; Z is any tape.  Paste the output into
lean/EightLaw.lean."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../tools/py'))
from bbtools import symtm
from bbtools.symtm import Config
M = "1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE"
P2 = "1 0 1 1 0 1 1 0 1 0 1 1"
P3 = "1 0 1 1 0 1 1 0 1 1 0 1 1 1"
Z2 = "1 0 1 1 0 1 1 0 1 1 0 1 0^inf"
Z3 = "1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 0^inf"
def P(name, start, end, doc):
    th, _ = symtm.prove(M, name, Config.parse(start), Config.parse(end), doc=doc, rotate=True)
    print(th); print()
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
