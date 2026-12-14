"""Write lean/Junction.lean: a tick whose carry runs out of the aligned low part of the up-counter into the junction,
for the four headers and both parities of V, proved along the symbolic run of tools/py/bbtools/symtm.py.

After the reading of a rebuild the up-counter is A (aligned with the gap) below the untouched top part T = 1 T' of
the old counter, whose cells are one cell short at the bottom (the junction `10` instead of the digit `100`).  When A
is all ones (w ones) the carry crosses the junction and the j low ones of T', writes a 1 aligned with A, and stops:
the zeros above it are the same cells in both grids, so the junction moves up to the next 1 (after z zeros), or,
if T' was all ones, the whole counter is aligned.  Used by lean/JunctionPhase.lean.

usage: python3 gen_junction.py > ../lean/Junction.lean
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools", "py"))
from bbtools.symtm import prove

M = "1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE"
HDRS = [("0", "0110101 0101"), ("1", "0110101 0111"), ("2", "0110101 1101"), ("3", "0110101 1111")]
VS = [("odd", "01 R", "11 R"), ("even", "(11)^i+1 01 R", "(01)^i+1 11 R")]
SHAPES = [   # name, before (left of the gap), after
    ("mid", "L 100 000", "L 10 100"),
    ("midz", "L 100 (000)^z+1 000", "L 10 (000)^z+1 100"),
    ("top", "0^inf", "0^inf 100"),
]
WS = [("", "", ""), ("w", "(100)^w+1", "(000)^w+1")]
out = []
for hn, H in HDRS:
    for vn, v0, v1 in VS:
        for sn, pre, post in SHAPES:
            for wn, W, W0 in WS:
                name = f"j{hn}_{sn}{wn}_{vn}"
                s = " ".join(f"{pre} (100)^j 10 {W} 0 D> {H} {v0}".split())
                e = " ".join(f"{post} (000)^j 000 {W0} 0 D> {H} {v1}".split())
                t, f = prove(M, name, s, e, doc=f"`{s}` --> `{e}`", rotate=True, max_seg=30, count_first=True)
                out.append(t)
                print(f"-- {name}: proved", file=sys.stderr)
print("import Machine\n\n/-! Carries across the junction, written by py/gen_junction.py (used by JunctionPhase.lean). -/\n\n"
      "set_option maxRecDepth 8192\nset_option maxHeartbeats 2000000\n\nnamespace H14216\n\nopen TM\n")
for t in out: print(t)
print("end H14216")
