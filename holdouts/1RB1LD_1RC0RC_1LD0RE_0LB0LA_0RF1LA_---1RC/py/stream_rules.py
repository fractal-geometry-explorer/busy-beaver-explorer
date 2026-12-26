"""Writes lean/StreamRules.lean: the 17 rules by which a trip right crosses the stream, one run of 1s at a time, each
proved from a symbolic trace by bbtools.symtm.prove (Lean checks them).

The stream, as a trip right finds it, is a word of runs of one to four 1s, each followed by a single 0. At the 0 before
each run the head is in one of seven phases: state C or E and the four cells just behind it
(the phase C after 1010 needs more cells behind it: they are 0010111 (00111)^j 010).

    python3 stream_rules.py > ../lean/StreamRules.lean
"""
import os
import sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../tools/py"))
from bbtools.symtm import prove, rules_file  # noqa: E402

M = "1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC"
# (phase state, cells behind the head, run of 1s, next phase state, cells written up to the next 0)
RULES = [
    ("C", "0001", 2, "E", "0011100"), ("C", "0001", 3, "C", "00111010"), ("C", "0001", 4, "E", "001110100"),
    ("C", "1001", 2, "E", "1011100"), ("C", "1001", 3, "C", "10111010"), ("C", "1001", 4, "E", "101110100"),
    ("C", "01000110", 1, "E", "0101110100"), ("C", "11000110", 1, "E", "1101110100"),
    ("E", "0010", 1, "C", "001001"),
    ("E", "0100", 2, "E", "0100010"), ("E", "0100", 3, "C", "01000110"), ("E", "0100", 4, "E", "010001100"),
    ("E", "1100", 1, "C", "110001"), ("E", "1100", 2, "E", "1100010"), ("E", "1100", 3, "C", "11000110"),
    ("E", "1100", 4, "E", "110001100"),
]
# The seventeenth rule, phase C after 1010 and a run of one 1: the head runs back left over j words 00111 (a carry).
CARRY = ("L 0 0 1 0 1 1 1 (00111)^j 0 1 0 C> 0 1 0 R", "L 1 1 1 (00111)^j 0 0 1 1 1 0 1 0 0 E> 0 R")
CARRY_RE = r"0010111(00111)*010$"

# The trip back, from the right end to the window: the head is in state D each time it first reaches the first cell of
# the next word (read from right to left).
BACK = [
    ("back_0101", "L 1 1 0 1 D> 0 R", "L D> 1 1 0 1 1 R"),
    ("back_11", "L 0 1 D> 1 R", "L D> 0 1 0 R"),
    ("back_01100", "L 0 0 0 1 1 D> 0 1 0 R", "L D> 0 1 0 1 0 1 1 1 R"),
    ("back_001", "L 1 1 0 D> 0 R", "L D> 1 1 0 1 R"),
    ("back_0100", "L 0 0 0 1 D> 0 (10101)^j 1 0 1 0 1 1 1 0 R", "L D> 0 1 0 1 0 (11010)^j 1 1 0 1 0 1 1 1 R"),
]


def back_pattern(lhs):
    """(cells left of the head, regular expression for the cells from the head on) of a rule back."""
    left, right = lhs[2:-2].split(" D> ")
    return left.replace(" ", ""), right.replace(" ", "").replace(")^j", ")*")


if __name__ == "__main__":
    thms = []
    for s, w, k, s2, out in RULES:
        lhs = f"L {' '.join(w)} {s}> 0 {' '.join('1' * k)} 0 R"
        rhs = f"L {' '.join(out)} {s2}> 0 R"
        thms.append(prove(M, f"cross_{s}{w}_{k}", lhs, rhs, doc=f"phase {s} after {w}, a run of {k} ones")[0])
    thms.append(prove(M, "cross_carry", *CARRY, doc="phase C after 0010111 (00111)^j 010, a run of one 1: a carry back over the j words",
                      rotate=True, max_seg=30)[0])
    for name, lhs, rhs in BACK:
        thms.append(prove(M, name, lhs, rhs, doc=f"the trip back over the word of {name[5:]}", rotate=True, max_seg=30)[0])
    print(rules_file("Machine", "H106785", thms,
                     f"# {M}: a trip right across the stream\n\nWritten by `py/stream_rules.py` (`bbtools.symtm.prove`). "
                     "In each rule the head starts on the 0 in front of a run of 1s and stops when it first reaches the 0 after it; "
                     "it never reads further right, and never goes further left than the cells shown."), end="")
