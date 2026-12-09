"""Write lean/StdRules.lean of 1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD: the sweep and the merge of its mirror image in
the form gen_clock.py gives the other clock machines (its own MirrorRules.lean uses a counter form).

usage (from the repository root): PYTHONPATH=tools/py python3 holdouts/R02-clock-word/py/gen_stdrules.py
"""
import os, sys
sys.path.insert(0, "holdouts/R02-clock-word/py")
import clockx
sys.path.insert(0, "holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py")
import gen_clock
m_orig = "1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD"
m = gen_clock.mirror(m_orig)
sw, _ = gen_clock.prove(m, "std_sweep", "L 0 0 0 0 F> 1 1 1 1 1 1 1^4*n 0 R", "L 0 0 0 1 0^4*n+6 A> 0 R",
                        doc="The sweep: `0 0 0 0 F> 1^(6+4n) 0` becomes `0 0 0 1 0^(6+4n) A> 0`.")
mg, _ = gen_clock.prove(m, "std_merge", "L 0 0 0 1 F> 1 R", "L F> 1 1 1 1 1 R",
                        doc="The merge: `0 0 0 1 F> 1` becomes `F> 1 1 1 1 1`.")
d = "holdouts/1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD/lean"
open(os.path.join(d, "StdRules.lean"), "w").write(gen_clock.rules_file(
    "MirrorMachine", "H44966M", [sw, mg],
    "The sweep and the merge of the tick in the form of `TM/ClockPhase.lean` (block `1^(6+4j)`, as for "
    "`1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF`), written by `bbtools.symtm.prove` "
    "(`holdouts/R02-clock-word/py/gen_stdrules.py`)."))
print(sw[:400]); print(mg[:300])
