"""Generate ../lean/StackRules.lean: the tape rules behind the stack map of 1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA
(lean/Stack.lean), each proved along a symbolic run (tools/py/bbtools/symtm.py).

usage: python3 stackrules.py > ../lean/StackRules.lean

S(a; c1, ..., ck) is `0^inf E> 0 (10)^a 1 1 0 [0 (10)^c1] ... [0 (10)^ck] 1 0^inf`.  The rules here are the pieces of
one round; lean/Stack.lean chains them (the drain loop by induction).
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tools", "py"))
from bbtools.symtm import prove, rules_file  # noqa: E402

M = "1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA"

RULES = [
    # the drain loop: one 0111 on the left is turned into one more 10 in each of the two runs right of the head
    ("dr_zero", "L 0 1 1 1 0 B> 1 0 0 1 1 0 0 (10)^q 0 R", "L 0 B> 1 0 0 1 0 1 1 0 0 (10)^q+1 0 R",
     "Drain, empty first run: `L 0111 0 B> 100 1100 (10)^q 0 R -> L 0 B> 100 (10)^1 1100 (10)^(q+1) 0 R`."),
    ("dr_even", "L 0 1 1 1 0 B> 1 0 0 (1010)^p+1 1 1 0 0 (10)^q 0 R",
     "L 0 B> 1 0 0 (1010)^p+1 1 0 1 1 0 0 (10)^q+1 0 R", "Drain, first run (10)^(2p+2)."),
    ("dr_odd", "L 0 1 1 1 0 B> 1 0 0 (1010)^p 1 0 1 1 0 0 (10)^q 0 R",
     "L 0 B> 1 0 0 (1010)^p+1 1 1 0 0 (10)^q+1 0 R", "Drain, first run (10)^(2p+1)."),
    # the end of the drains at the left end of the tape
    ("ex_zero", "0^inf B> 1 0 0 1 1 0 0 (10)^q R", "0^inf E> 0 1 0 1 1 0 0 (10)^q+1 R",
     "Exit, empty first run: back at the left end, S-shape with first block 1."),
    ("ex_even", "0^inf B> 1 0 0 (1010)^p+1 1 1 0 0 (10)^q R", "0^inf E> 0 (1010)^p+1 1 0 1 1 0 0 (10)^q+1 R",
     "Exit, first run (10)^(2p+2)."),
    ("ex_odd", "0^inf B> 1 0 0 (1010)^p 1 0 1 1 0 0 (10)^q R", "0^inf E> 0 (1010)^p 1 0 1 0 1 1 0 0 (10)^q+1 R",
     "Exit, first run (10)^(2p+1)."),
    # push: first block odd
    ("push_setup", "0^inf E> 0 (1010)^x+2 1 0 1 1 0 0 R", "0^inf (0111)^x 0 B> 1 0 0 1 1 0 0 1 0 0 1 0 1 0 R",
     "Push, first block 2x+5: E packs it into 0111 words and the first drain starts; the stack is not touched."),
    ("push3", "0^inf E> 0 1 0 1 0 1 0 1 1 0 0 R", "0^inf E> 0 1 1 0 0 1 0 0 1 0 1 0 R",
     "Push, first block 3: S(3; c, ...) -> S(0; 1, c + 2, ...)."),
    ("halt_s1", "0^inf E> 0 1 0 1 1 0 0 R", "0^inf C> 0 0 0 0 1 0 1 0 R",
     "S(1; ...): in 15 steps the head is in state C on a 0, which has no transition."),
    # A(a) = 0^inf E> 0 (10)^a 1 0^inf
    ("halt_a0", "0^inf E> 0 1 0^inf", "0^inf C> 0 0 0 1 0 0^inf",
     "A(0): in 7 steps the head is in state C on a 0, which has no transition."),
    ("a_odd_setup", "0^inf E> 0 (1010)^x 1 0 1 0^inf", "0^inf (0111)^x 0 B> 1 0 0 1 0 1 0 0^inf",
     "A(2x+1): E packs the block into 0111 words and the first drain starts."),
    ("dra_zero", "L 0 1 1 1 0 B> 1 0 0 0^inf", "L 0 B> 1 0 0 1 0 1 0 1 0 0^inf",
     "Drain at the right end of the tape: `L 0111 0 B> 100 (10)^p 0^inf -> L 0 B> 100 (10)^(p+3) 0^inf`, p = 0."),
    ("dra_even", "L 0 1 1 1 0 B> 1 0 0 (1010)^p+1 0^inf", "L 0 B> 1 0 0 (1010)^p+2 1 0 0^inf",
     "Drain at the right end, p = 2p'+2."),
    ("dra_odd", "L 0 1 1 1 0 B> 1 0 0 (1010)^p 1 0 0^inf", "L 0 B> 1 0 0 (1010)^p+2 0^inf",
     "Drain at the right end, p = 2p'+1."),
    ("exa_zero", "0^inf B> 1 0 0 0^inf", "0^inf E> 0 1 0 1 0 1 0^inf",
     "Exit at the left end: `0^inf B> 100 (10)^p 0^inf -> A(p+2)`, p = 0."),
    ("exa_even", "0^inf B> 1 0 0 (1010)^p+1 0^inf", "0^inf E> 0 (1010)^p+2 1 0^inf", "Exit, p = 2p'+2."),
    ("exa_odd", "0^inf B> 1 0 0 (1010)^p 1 0 0^inf", "0^inf E> 0 (1010)^p+1 1 0 1 0^inf", "Exit, p = 2p'+1."),
    ("a_even_setup", "0^inf E> 0 (1010)^x+2 1 0^inf", "0^inf (0111)^x 0 B> 1 0 0 1 1 0 0 1 0 1 0 0^inf",
     "A(2x+4): E packs the block and the drains of S start."),
    ("a2", "0^inf E> 0 1 0 1 0 1 0^inf", "0^inf E> 0 1 1 0 0 1 0 1 0^inf", "A(2) -> S(0; 1)."),
    # the sweep (first block even): forward phase
    ("a_fwd", "0^inf E> 0 (1010)^x+2 1 1 0 0 R", "0^inf (0111)^x+1 0 1 0 1 0 1 0 1 0 F> R",
     "Sweep, first block 2x+4: E packs it into 0111 words and F starts right."),
    ("fp", "L 1 0 F> (1010)^n 1 0 1 0 0 (10)^z 0 R", "L 1 0 (1110)^n 1 0 1 0 (10)^z 1 0 F> R",
     "Sweep, forward over a pair (2n+2, z) of blocks, the first even."),
    # the sweep: the four ends
    ("t_odd_last", "L 1 0 F> (1010)^w+3 1 0 1 0^inf", "L 1 0 (1110)^w+4 E> 1 1 0^inf",
     "Sweep end, last block 2w+7 (odd): the absorb phase starts."),
    ("t_odd", "L 1 0 F> (1010)^w+3 1 0 0 (10)^v 0 R", "L 1 0 (1110)^w+1 B> 1 0 0 1 1 0 0 1 0 1 0 (10)^v 0 R",
     "Sweep end, block 2w+7 (odd) followed by a block v and more: the drain phase starts."),
    ("t_odd_end", "L 1 0 F> (1010)^w+3 1 0 0 (10)^v 1 0^inf", "L 1 0 (1110)^w+1 B> 1 0 0 1 1 0 0 1 0 1 0 (10)^v 1 0^inf",
     "Sweep end, block 2w+7 (odd) followed by a last block v: the drain phase starts."),
    ("t_even_last", "L 1 0 F> (1010)^n+2 1 0^inf", "L 1 0 (1110)^n B> 1 0 0 1 1 0 0 1 0 1 0 0^inf",
     "Sweep end, last block 2n+4 (even, unpaired): the drain phase starts."),
    ("t_pair_last", "L 1 0 F> (1010)^n+2 0 (10)^z 1 0^inf", "L 1 0 (1110)^n+1 E> 1 1 0 1 0 1 (01)^z 0 1 0 1 0^inf",
     "Sweep end, last pair (2n+4, z): the absorb phase starts."),
    # the absorb phase: E going left takes in the words 10 and 1110
    ("q10", "L 1 0 E> 1 (10)^n 1 0^inf", "L E> 1 1 0 (10)^n 1 0^inf", "Absorb a 10: one more 10 on the right."),
    ("q1110", "L 1 1 1 0 E> 1 (10)^n 1 0^inf", "L E> 1 1 0 1 0 1 (01)^n 0 1 0^inf",
     "Absorb a 1110: three more 10s on the right (a trip to the right end and back)."),
    ("q_end", "0^inf E> 1 (10)^n 1 0^inf", "0^inf E> 0 1 0 (10)^n 1 0^inf", "The absorb phase ends at the left end."),
    # gdr: the drain loop with 10 words before the 0111
    ("gdr_zero", "L 0 1 1 (10)^m 1 0 B> 1 0 0 1 1 0 0 (10)^q 0 R", "L 0 B> 1 0 0 1 (01)^m 0 1 1 0 0 1 0 (10)^q 0 R",
     "Drain past 10 words: `L 0 11 (10)^(m+1) B> 100 1100 (10)^q 0 R -> L 0 B> 100 (10)^(m+1) 1100 (10)^(q+1) 0 R`."),
    ("gdr_even", "L 0 1 1 (10)^m 1 0 B> 1 0 0 (1010)^p+1 1 1 0 0 (10)^q 0 R",
     "L 0 B> 1 0 0 1 (01)^m 0 1 0 1 0 1 (0101)^p 1 0 0 1 0 (10)^q 0 R", "Drain past 10 words, first run 2p+2."),
    ("gdr_odd", "L 0 1 1 (10)^m 1 0 B> 1 0 0 (1010)^p 1 0 1 1 0 0 (10)^q 0 R",
     "L 0 B> 1 0 0 1 (01)^m 0 1 0 1 (0101)^p 1 0 0 1 0 (10)^q 0 R", "Drain past 10 words, first run 2p+1."),
]


def main():
    ths = [prove(M, name, a, b, doc=doc, rotate=True, max_seg=20)[0] for name, a, b, doc in RULES]
    sys.stdout.write(rules_file("Machine", "H55875", ths, f"Stack-map rules of {M}, generated by `py/stackrules.py`; "
                                "do not edit by hand."))


if __name__ == "__main__":
    main()
