"""Generate EPhase.lean: the block rules of the E-phase of 1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD (used by
py/handsim.py), proved along the symbolic run (tools/py/bbtools/symtm.py).

usage: python3 erules.py > EPhase.lean

Every rule goes from a round start  W 1 B> 1 (01)^q 1^r  to the next one.  L is any tape (never visited), R any tape,
0^inf blank tape.  Even and odd q are written q = 2x and q = 2x+1 ((0101)^x), and r = 2y+2 ((11)^y)."""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tools", "py"))
from bbtools.symtm import prove, rules_file  # noqa: E402

M = "1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD"

RULES = [
    ("z_round2", "L 1 0 0 1 B> 1 (01)^q 1 1 R", "L 1 1 B> 1 (01)^q+2 R",
     "A zero round on the last two zeros of a block of zeros (the zeros are used up)."),
    ("z_restart", "L 0 0 0 0 0 1 B> 1 (01)^q 0^inf", "L 1 B> 1 0 1 1 1 1 1 (11)^q 1 0^inf",
     "No ones left, five zeros on the left: the q copies of `01` become 2q+5 ones."),
    ("b_restart", "0^inf 1 B> 1 (01)^q 0^inf", "0^inf 1 B> 1 0 1 1 1 1 1 (11)^q 1 0^inf",
     "The same at the left end of the tape: this passes through the blank-tape configuration C(2q+4)."),
    ("end_restart", "0^inf 1 1 B> 1 (01)^q 0^inf", "0^inf 1 B> 1 0 1 1 1 (11)^q 0^inf",
     "No ones left and only the leading 1 on the left: the q copies become 2q+2 ones (seen in the run of this table "
     "started in state E, the holdout 1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE)."),
    ("plant", "L 1 B> 1 (01)^q 1 0^inf", "L 1 (01)^q 1 B> 1 0 1 0^inf",
     "One 1 left: the head block's copies are left behind as a block `1 (01)^q` and a new head block starts."),
    ("spawn_zp_even", "L 0 0 0 0 0 0 0 0 0 1 1 B> 1 (0101)^x 1 1 1 1 (11)^y 0^inf",
     "L 0 1 0 1 0 1 0 1 0 (1010)^x 1 B> 1 0 1 1 1 1 (11)^y 0^inf",
     "A single `01` after zeros (Z P1), q = 2x even: eight zeros and the `01` become q+4 copies of `01` and a zero; "
     "one 1 is used: W Z(a+8) P1, (2x, 2y+4) -> W Z(a) P(2x+4) Z1, (1, 2y+3)."),
    ("spawn_zp_odd", "L 0 0 0 0 0 0 0 0 0 1 1 B> 1 0 1 (0101)^x 1 1 (11)^y 1 1 0^inf",
     "L 0 1 0 1 0 1 0 1 0 1 0 1 0 (1010)^x 0 (00)^y 0 1 B> 1 0 1 0^inf",
     "The same with q = 2x+1 odd: all the ones become zeros, a new block of zeros (an E-phase inside the E-phase): "
     "W Z(a+8) P1, (2x+1, 2y+4) -> W Z(a) P(2x+6) Z(2y+3), (1, 0)."),
    ("spawn_p_odd", "L 0 1 1 1 B> 1 0 1 (0101)^x 1 1 1 1 (11)^y 0^inf",
     "L 1 0 1 0 (1010)^x 1 B> 1 0 1 1 1 1 (11)^y 0^inf",
     "A separator `1` after copies of `01`, q = 2x+1 odd: the head block is planted, one 1 is used: "
     "W P(a+1) 1, (2x+1, 2y+4) -> W P(a) 1 P(2x+1) Z1, (1, 2y+3)."),
    ("spawn_p_even", "L 0 1 1 1 B> 1 (0101)^x 1 1 (11)^y 1 1 0^inf",
     "L 1 0 1 0 (1010)^x 0 (00)^y 0 1 B> 1 0 1 0^inf",
     "The same with q = 2x even: the head block is planted and all the ones become zeros: "
     "W P(a+1) 1, (2x, 2y+4) -> W P(a) 1 P(2x+1) Z(2y+3), (1, 0)."),
    ("spawn_end_odd", "0^inf 1 1 B> 1 0 1 (0101)^x 1 1 (11)^y 1 1 0^inf",
     "0^inf 1 0 1 0 1 0 1 0 1 0 1 0 (1010)^x 0 (00)^y 0 1 B> 1 0 1 0^inf",
     "At the left end of the tape, q = 2x+1 odd: the start of an E-phase: "
     "$ 1, (2x+1, 2y+4) -> $ 1 P(2x+5) Z(2y+3), (1, 0)."),
    ("spawn_end_even", "0^inf 1 1 B> 1 (0101)^x 1 1 1 1 (11)^y 0^inf",
     "0^inf 1 0 1 0 1 0 1 0 (1010)^x 1 B> 1 0 1 1 1 1 (11)^y 0^inf",
     "At the left end of the tape, q = 2x even: $ 1, (2x, 2y+4) -> $ 1 P(2x+3) Z1, (1, 2y+3)."),
    ("spawn_end_even2", "0^inf 1 1 B> 1 (0101)^x 1 1 0^inf",
     "0^inf 1 0 1 0 1 0 1 0 (1010)^x 1 B> 1 0 1 1 0^inf",
     "The same with two ones: $ 1, (2x, 2) -> $ 1 P(2x+3) Z1, (1, 1)."),
    ("spawn_zp_even_ro", "L 0 0 0 0 0 0 0 0 0 1 1 B> 1 (0101)^x 1 1 1 (11)^y 0^inf",
     "L 0 1 0 1 0 1 0 1 0 (1010)^x 1 B> 1 0 1 1 1 (11)^y 0^inf",
     "spawn_zp_even with an odd number of ones: W Z(a+8) P1, (2x, 2y+3) -> W Z(a) P(2x+4) Z1, (1, 2y+2)."),
    ("spawn_zp_odd_ro", "L 0 0 0 0 0 0 0 0 0 1 1 B> 1 0 1 (0101)^x 1 1 (11)^y 1 0^inf",
     "L 0 1 0 1 0 1 0 1 0 1 0 1 0 (1010)^x 0 (00)^y 1 B> 1 0 1 0^inf",
     "spawn_zp_odd with an odd number of ones: W Z(a+8) P1, (2x+1, 2y+3) -> W Z(a) P(2x+6) Z(2y+2), (1, 0)."),
    ("spawn_p_odd_ro", "L 0 1 1 1 B> 1 0 1 (0101)^x 1 1 1 (11)^y 0^inf",
     "L 1 0 1 0 (1010)^x 1 B> 1 0 1 1 1 (11)^y 0^inf",
     "spawn_p_odd with an odd number of ones: W P(a+1) 1, (2x+1, 2y+3) -> W P(a) 1 P(2x+1) Z1, (1, 2y+2)."),
    ("spawn_p_even_ro", "L 0 1 1 1 B> 1 (0101)^x 1 1 (11)^y 1 0^inf",
     "L 1 0 1 0 (1010)^x 0 (00)^y 1 B> 1 0 1 0^inf",
     "spawn_p_even with an odd number of ones: W P(a+1) 1, (2x, 2y+3) -> W P(a) 1 P(2x+1) Z(2y+2), (1, 0)."),
    ("spawn_end_odd_ro", "0^inf 1 1 B> 1 0 1 (0101)^x 1 1 (11)^y 1 0^inf",
     "0^inf 1 0 1 0 1 0 1 0 1 0 1 0 (1010)^x 0 (00)^y 1 B> 1 0 1 0^inf",
     "spawn_end_odd with an odd number of ones: $ 1, (2x+1, 2y+3) -> $ 1 P(2x+5) Z(2y+2), (1, 0)."),
    ("spawn_end_even_ro", "0^inf 1 1 B> 1 (0101)^x 1 1 1 (11)^y 0^inf",
     "0^inf 1 0 1 0 1 0 1 0 (1010)^x 1 B> 1 0 1 1 1 (11)^y 0^inf",
     "spawn_end_even with an odd number of ones: $ 1, (2x, 2y+3) -> $ 1 P(2x+3) Z1, (1, 2y+2)."),
    ("fatal", "L 1 0 0 1 B> 1 (01)^q 0^inf", "L D> 1 1 1 1 1 1 (11)^q 1 0^inf",
     "No ones left and exactly two zeros before a 1 (W Z2 with W ending in 1 or in a copy of `01`): the head reaches "
     "that 1 in state D, and D1 halts."),
    ("merge_zpz", "L 0 (01)^b 0 1 B> 1 (01)^q 1 1 R", "L 1 B> 1 (01)^q+b+2 R",
     "The head block meets a planted block `(01)^b 0` between zeros and swallows it."),
    ("merge_ppz", "L 0 1 0 1 1 (01)^b 0 1 B> 1 (01)^q 1 1 R", "L 1 B> 1 (01)^q+b+4 R",
     "The same after a separator `1`: two copies of `01` on its left are used too."),
    ("merge_end_pz", "0^inf 1 (01)^b 0 1 B> 1 (01)^q 1 1 R", "0^inf 1 B> 1 (01)^q+b+3 R",
     "The same at the left end of the tape."),
    ("merge_zp1", "L 0 (01)^b 1 0 1 1 B> 1 (01)^q 1 1 R", "L 1 B> 1 (01)^q+b+3 R",
     "The head block swallows a planted block `(01)^b 1 01` after a zero."),
    ("merge_pp1", "L 0 1 0 1 1 (01)^b 1 0 1 1 B> 1 (01)^q 1 1 R", "L 1 B> 1 (01)^q+b+5 R",
     "The same after a separator `1`."),
    ("merge_end_pp1", "0^inf 1 (01)^b 1 0 1 1 B> 1 (01)^q 1 1 R", "0^inf 1 B> 1 (01)^q+b+4 R",
     "The same at the left end of the tape."),
    ("merge_end_p1", "0^inf 1 0 1 1 B> 1 (01)^q 1 1 R", "0^inf 1 B> 1 (01)^q+3 R",
     "A last copy of `01` at the left end of the tape."),
]


def main():
    ths = []
    for name, a, b, doc in RULES:
        ths.append(prove(M, name, a, b, doc=doc, rotate=True, count_first=True, max_seg=16)[0])
    sys.stdout.write(rules_file("Machine", "H10442", ths, f"E-phase rules of {M}, generated by `erules.py`; do not edit by hand."))


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--try":
        for name, a, b, doc in RULES:
            try:
                txt, fin = prove(M, name, a, b, rotate=True, count_first=True, max_seg=16)
                print("OK  ", name, "->", fin)
            except Exception as e:
                print("FAIL", name, str(e)[:250])
    else:
        main()
