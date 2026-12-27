"""Generate lean/EndRules.lean for 1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC (run from the repository root):
the pieces of the two ways a run can end, and of a run that is used up before the other, proved by
bbtools.symtm for all parameters and every tape in L and R.  lean/Ends.lean, lean/UsedUp.lean,
lean/RightUp.lean and lean/Carry.lean compose them."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tools", "py"))
from bbtools import symtm
from bbtools.machine import Machine
M = "1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC"
RULES = [
    ("frame", "From `D> 0` between two runs of pairs to the frame of the inner cycles.",
     "L (10)^p+2 D> 0 (10)^q+1 R", "L (10)^p 1 1 1 1 C> 1 0 0 (10)^q R"),
    ("meet", "Both runs are used up together at a separator 1: everything between becomes one run of pairs.",
     "L 0 0 1 0 (1111)^2*u+1 C> 1 0 0 1 0 1 0 1 R", "L 0 D> 0 1 0 1 0 1 0 (1010)^2*u+1 1 0 0 1 R"),
    ("carry_halt", "With only blank on the left the run is carried over pair by pair, and `0 1 1` behind it halts.",
     "L 0 0 D> 0 (10)^j+2 0 1 1 R", "L 1 0 (10)^j+1 0 0 1 0 1 E> 1 R"),
    ("frame_halt", "The last inner cycle, with `0 1 1` behind the right run, halts too.",
     "L (10)^p+2 (1111)^2*u+1 C> 1 0 0 1 0 0 1 1 R", "L (10)^p+1 1 1 (1111)^2*u+1 1 1 1 0 1 0 1 E> 1 R"),
    ("loop", "The endless loop: `1 A> (10)^m` on a blank tape gains three pairs.",
     "0^inf 1 A> (10)^m 0^inf", "0^inf 1 A> 1 0 1 (01)^m 0 1 0^inf"),
    ("into_loop0", "Both runs are used up together and nothing is behind, right run of even length at the start of the cycles.",
     "0^inf (1111)^2*u+1 C> 1 0^inf", "0^inf 1 A> 1 0 1 0 (1010)^2*u+1 1 0 1 0^inf"),
    ("into_loop1", "The same, right run of odd length.",
     "0^inf (1111)^2*u+1 C> 1 0 0 1 0^inf", "0^inf 1 A> 1 0 1 0 (1010)^2*u+1 1 0 1 0 1 0 1 0 1 0^inf"),
    ("gone0_even", "The left run is used up at a separator 0, none of its pairs left.",
     "L 0 0 (1111)^2*u+1 C> 1 0 0 (10)^k+2 R", "L 0 D> 0 1 0 1 (0101)^2*u+1 0 1 1 0 (10)^k R"),
    ("gone0_odd", "The left run is used up at a separator 0, one of its pairs left.",
     "L 0 0 1 0 (1111)^2*u+1 C> 1 0 0 (10)^k+2 R", "L 0 D> 0 1 0 1 0 1 0 (1010)^2*u+1 1 0 0 (10)^k R"),
    ("gone1_even", "The left run is used up at a separator 1^(2j+1), none of its pairs left.",
     "L 0 (11)^j 1 (1111)^2*u+1 C> 1 0 0 (10)^k R", "L 0 D> 0 1 (01)^j (0101)^2*u+1 0 0 (10)^k R"),
    ("gone1_odd", "The left run is used up at a separator 1^(2j+1), one of its pairs left.",
     "L 0 (11)^j 1 1 0 (1111)^2*u+1 C> 1 0 0 (10)^k+2 R", "L 0 D> 0 1 (01)^j 0 1 0 1 (0101)^2*u+1 0 1 1 0 (10)^k R"),
    ("right_even", "The right run is used up and nothing is behind it, none of its pairs left.",
     "L (10)^p+2 (1111)^2*u+1 C> 1 0^inf", "L (10)^p 1 0 D> 0 1 0 1 0 1 (0101)^2*u+1 0 1 0^inf"),
    ("right_odd", "The same, one of its pairs left.",
     "L (10)^p+2 (1111)^2*u+1 C> 1 0 0 1 0^inf", "L (10)^p 1 0 D> 0 1 0 1 0 1 (0101)^2*u+1 0 1 0 1 0 1 0 1 0^inf"),
    ("over0_even", "The right run is used up at a separator 0 before the last run, none of its pairs left.",
     "L (10)^p+3 (1111)^2*u+1 C> 1 0 0 0 (10)^s+1 0^inf",
     "L (10)^p 1 0 D> 0 1 0 1 0 1 0 1 0 (1010)^2*u+1 1 0 (10)^s 1 0 1 0^inf"),
    ("over0_odd", "The same, one of its pairs left: the cycles go on in the last run.",
     "L (10)^p+2 (1111)^2*u+1 C> 1 0 0 1 0 0 (10)^s+1 0^inf",
     "L (10)^p 1 1 1 1 1 (1111)^2*u+1 1 1 1 C> 1 0 0 1 0 (10)^s 1 0 1 0^inf"),
    ("over1_odd", "The right run is used up at a separator 1 before the last run, one of its pairs left.",
     "L (10)^p+4 (1111)^2*u+1 C> 1 0 0 1 0 1 (10)^s+1 0^inf",
     "L (10)^p 1 0 D> 0 1 0 1 0 1 0 1 0 1 0 1 (0101)^2*u+1 0 1 (01)^s+1 0 1 0^inf"),
    ("over1_even", "The same, none of its pairs left: the last run goes to the left and a new chain starts.",
     "L (10)^p+1 (1111)^2*u+1 C> 1 0 0 1 (10)^s+3 0^inf",
     "L (10)^p 1 1 (1111)^2*u+1 1 1 1 (10)^s 1 0 D> 0 (10)^11 0^inf"),
    ("c_start", "Nothing on the left: the first run on the right is carried over.",
     "0^inf D> 0 (10)^r+2 R", "0^inf (10)^r+2 0 0 1 C> R"),
    ("c_one", "Carrying: a separator 1 and the run behind it.",
     "L (10)^k+1 0 0 1 C> 1 (10)^s+2 R", "L (10)^k+2 0 (10)^s+1 0 0 1 C> R"),
    ("c_zero", "Carrying: a separator 0 turns the run behind it into ones.",
     "L (10)^k+1 0 0 1 C> 0 (10)^s+1 R", "L (10)^k+1 0 0 (11)^s+2 A> R"),
    ("c_blank", "Carrying: nothing is left on the right.",
     "L (10)^k+3 0 0 1 C> 0^inf", "L (10)^k+1 1 0 D> 0 (10)^11 0^inf"),
    ("a_zero", "Carrying with ones: a separator 0 and the run behind it.",
     "L (10)^k+1 0 0 (11)^s+3 A> 0 (10)^t+3 R", "L (10)^k 1 (10)^s+5 0 0 (11)^t+2 A> R"),
    ("a_one", "Carrying with ones: a separator 1 and the run behind it.",
     "L (10)^k+1 0 0 (11)^s+3 A> 1 (10)^t+4 R", "L (10)^k 1 (10)^s+6 0 (10)^t+1 0 0 1 C> R"),
    ("a_blank", "Carrying with ones: nothing is left on the right.",
     "L (10)^k+1 0 0 (11)^s+5 A> 0^inf", "L (10)^k+1 (10)^s+5 1 0 D> 0 (10)^11 0^inf"),
]
m = Machine.parse(M)
out = [symtm.prove(m, name, a, b, doc=doc, rotate=True, count_first=True, max_seg=40)[0] for name, doc, a, b in RULES]
sys.stdout.write(symtm.rules_file("Machine", "H131324", out,
                                  f"Pieces of the two ends of {M}, and of a run that is used up first; generated by `py/gen_ends.py`; do not edit by hand."))
