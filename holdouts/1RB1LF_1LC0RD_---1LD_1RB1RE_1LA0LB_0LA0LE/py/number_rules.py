"""Generate lean/NumberRules.lean: what the head does at each part of the tape when it comes in from the right as `A> 1010`
(tools/py/bbtools/symtm.py: the symbolic run, proved step by step).  lean/OneNumber.lean puts them together.

usage: python3 number_rules.py > ../lean/NumberRules.lean
       python3 number_rules.py end > ../lean/EndRules.lean      (the big block and the last gap; put together in lean/RightEnd.lean)
       python3 number_rules.py many > ../lean/ManyRules.lean    (several marks; put together in lean/ManyMarks.lean)

Tapes left to right, `S>` the head in state S on the next cell, `(10)^n` n copies of `10`, L and R any tape, `0^inf` blank.
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tools", "py"))
from bbtools import symtm  # noqa: E402

symtm.MAX_CARRY = 10        # E crosses `100` runs with up to five cells in tow
M = "1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE"
NS = "H34042"

RULES = [
    ("in_gap", "L (10)^g+1 A> 1 0 1 0 R", "L A> 1 (01)^g+1 0 1 0 R", "Going left, the head passes a gap `(10)^(g+1)`."),
    ("in_run", "L (100100)^n+1 A> 1 0 1 0 R", "L A> 1 0 1 0 (111111)^n+1 R", "Going left, the head passes a run `(100)^(2n+2)`."),
    ("outB_gap", "L B> (10)^g+1 R", "L (01)^g+1 B> R", "Going right in state B, it passes the gap."),
    ("outB_run", "L B> (111111)^n+1 R", "L (001001)^n+1 B> R", "Going right in state B, it passes the run."),
    ("outE_gap", "L 1 E> (10)^g+1 R", "L (10)^g+1 1 E> R", "Going right in state E, it passes the gap."),
    ("outE_run", "L 1 E> (111111)^n+1 R", "L (010010)^n+1 1 E> R", "Going right in state E, it passes the run."),
    ("left_end", "0^inf (10)^k+1 A> 1 0 1 0 R", "0^inf 1 0 (10)^k+1 1 0 1 0 1 E> R",
     "At the left end the head turns round and the first gap grows by two."),
    ("mark_eats", "L 1 0 0 1 1 0 (10)^y A> 1 0 1 0 R", "L 1 1 0 1 0 1 (01)^y 0 1 0 1 B> R",
     "A mark `110` turns the head round and takes one `100` from the run left of it."),
    ("mark_in", "L (10)^g+3 1 1 0 (10)^y A> 1 0 1 0 R", "L A> 1 (01)^g+2 1 0 1 0 1 (01)^y 0 1 0 R",
     "With no run left of it, the mark lets the head pass to the left."),
    ("mark_out", "L 1 0 1 E> (10)^g 1 1 (01)^y+2 0 1 0 R", "L 1 0 (10)^g 0 1 (01)^y+2 0 1 0 1 B> R",
     "Coming back in state E, the head passes the mark, which becomes a single `100` between two gaps."),
    ("mark_new_B", "L 1 0 0 1 0 0 (101010)^t 1 0 1 0 0 1 0 (10)^k A> 1 0 1 0 R",
     "L 1 0 0 1 1 0 1 0 (010010)^t 0 1 0 0 1 0 (10)^k 1 0 1 B> R",
     "A single `100` behind a gap `(10)^(3t+1)`: the gap becomes the run `(100)^(2t+2)`, with a new mark left of it."),
    ("mark_new_E", "L 1 0 0 1 0 0 (101010)^t 1 0 1 0 1 0 0 1 0 (10)^k A> 1 0 1 0 R",
     "L 1 0 0 1 1 0 1 0 0 1 (001001)^t 0 0 1 0 (10)^k 1 0 1 0 1 E> R",
     "The same behind a gap `(10)^(3t+2)`; the head leaves in state E."),
]

# the right end: the head comes out of the row as `1 B>` or `101 E>` and goes back in as `A> 1010`
END_RULES = [
    ("blockA_B", "L 1 B> (111111)^m+1 1 1 1 1 1 0 1 1 0^inf",
     "L A> 1 0 1 0 1 1 (111111)^m 1 1 1 1 1 1 1 1 1 1 1 1 0^inf", "The first form of the block, entered in state B."),
    ("blockA_E", "L 1 0 1 E> (111111)^m+1 1 1 1 1 1 0 1 1 0^inf",
     "L A> 1 0 1 0 1 1 1 1 1 1 (111111)^m+1 1 1 0^inf", "The first form of the block, entered in state E."),
    ("blockB_B", "L 1 B> (111111)^m+2 1 1 0^inf", "L A> 1 0 1 0 1 1 (111111)^m+1 1 1 1 0 1 1 0^inf",
     "The second form of the block, entered in state B."),
    ("gapEnd_B", "L 1 B> (10)^y+2 1 1 0^inf", "L A> 1 0 1 (01)^y+2 1 0^inf", "A long last gap, entered in state B."),
    ("gapEnd_E", "L 1 0 1 E> (10)^y+4 1 1 0^inf", "L A> 1 0 1 (01)^y+2 1 0 1 0 1 0 1 0 1 1 0^inf",
     "A long last gap, entered in state E."),
    ("gapH_B", "L 1 B> (10)^y+2 1 1 0 1 0 1 0 1 0 1 1 0^inf", "L A> 1 0 1 (01)^y+2 1 1 0 1 0 1 0 1 1 0^inf",
     "The last gap after one entry in state E, entered in state B."),
    ("gapK_B", "L 1 B> (10)^y+2 1 1 1 0 1 0 1 0 1 1 0^inf", "L A> 1 0 1 (01)^y+2 0 1 1 0 1 0 1 0 1 0 1 1 0^inf",
     "The other form of that gap, entered in state B."),
    ("tip_mark", "L 1 0 1 E> 1 1 0^inf", "L 1 0 0 1 1 0 1 E> 0^inf", "Behind a used-up block a mark `110` is left at the very end."),
    ("tip_eats", "L 0 1 0 0 1 1 0 (10)^y 1 E> 0^inf", "L 0 1 1 0 1 0 1 (01)^y 0 1 E> 0^inf",
     "At the blank end the mark takes one `100` and the gap behind it grows by 2."),
    ("tip_in", "L (10)^g+3 1 1 0 (10)^y 1 E> 0^inf", "L A> 1 (01)^g+2 1 0 1 0 1 (01)^y 1 0^inf",
     "With no `100` left the head passes the mark to the left."),
    ("tip_out", "L 1 0 1 E> (10)^g 1 1 (01)^y+3 1 0^inf", "L 1 0 (10)^g 0 1 (01)^y+3 0 1 E> 0^inf",
     "Coming back in state E, it leaves a single `100` in place of the mark and runs to the blank end."),
    ("tip_back", "L (10)^y+3 1 E> 0^inf", "L A> 1 (01)^y+3 1 0^inf", "At the blank end behind a gap the head turns round."),
    ("gapH_E", "L 1 0 0 1 0 0 1 0 1 E> (101010)^a+1 1 0 1 1 0 1 0 1 0 1 0 1 1 0^inf",
     "L 1 0 0 1 1 0 1 0 (010010)^a+1 0 1 0 0 1 0 1 0 1 0 1 0 1 0 1 E> 0^inf",
     "The last gap after an entry in state E, entered in state E again: a new block and a new mark."),
    ("gapK_E", "L 1 0 0 1 0 0 1 0 1 E> (101010)^a+1 1 1 1 0 1 0 1 0 1 1 0^inf",
     "L 1 0 0 1 1 0 1 0 (010010)^a+1 0 1 0 0 1 0 1 0 1 0 1 E> 0^inf", "The same for the other form of that gap."),
    ("tail1_B", "L 1 B> (111111)^m+1 1 0 1 1 0^inf", "L A> 1 0 1 0 (111111)^m+1 1 1 0^inf",
     "A new block with a short gap behind it, entered in state B: the gap loses one `10`."),
    ("tail2_B", "L 1 B> (111111)^m+1 1 0 1 0 1 1 0^inf", "L A> 1 0 1 0 (111111)^m+1 1 0 1 1 0^inf", "The same with a longer gap."),
    ("tail3_B", "L 1 B> (111111)^m+1 1 0 1 0 1 0 1 1 0^inf", "L A> 1 0 1 0 (111111)^m+1 1 0 1 0 1 1 0^inf", "The same with a longer gap."),
]

# marks whose left side sends the head back in state B, and gaps that are 0 mod 3
MANY_RULES = [
    ("bounce", "L 1 B> (10)^g+1 1 1 (01)^y+2 0 1 0 R", "L A> 1 0 1 (01)^g+1 1 1 (01)^y+1 0 1 0 R",
     "Coming back in state B, the head bounces off the mark and goes left again."),
    ("merge", "L 1 B> (10)^g 1 1 1 (01)^y+1 0 1 0 R", "L 1 (01)^g 0 (10)^y+1 1 0 1 0 1 E> R",
     "Back in state B a second time, it wipes the mark out: the two gaps become one."),
    ("split0", "L 1 0 0 1 0 0 1 0 1 E> (101010)^a+1 1 1 1 (01)^y+3 0 1 0 R",
     "L 1 0 0 1 1 0 1 (001001)^a+1 0 0 1 0 0 1 (01)^y+2 0 1 0 1 B> R", "Back in state E the second time, gap 0 mod 3."),
    ("split1", "L 1 0 0 1 0 0 1 0 1 E> (101010)^a+1 1 0 1 1 1 (01)^y+3 0 1 0 R",
     "L 1 0 0 1 1 0 1 0 (010010)^a+1 0 1 0 0 1 0 (10)^y+2 1 0 1 0 1 E> R", "Back in state E the second time, gap 1 mod 3."),
    ("split2", "L 1 0 0 1 0 0 1 0 1 E> (101010)^a+1 1 0 1 0 1 1 1 (01)^y+3 0 1 0 R",
     "L 1 0 0 1 1 0 1 0 0 1 (001001)^a+1 1 0 1 0 0 1 0 0 1 (01)^y+1 0 1 0 1 B> R", "Back in state E the second time, gap 2 mod 3."),
    ("two_marks", "L 1 0 0 1 0 0 (101010)^t+1 1 0 0 (10)^k+2 A> 1 0 1 0 R",
     "L 1 0 0 1 1 0 1 (001001)^t 0 0 1 1 0 1 0 0 1 0 0 1 (01)^k 0 1 0 1 B> R",
     "A single `100` behind a gap that is 0 mod 3: the new run comes with a second mark."),
    ("blockH0", "L 0 1 0 0 1 0 0 1 0 1 E> (101010)^a+1 1 1 0 1 0 1 0 1 0 1 1 0^inf",
     "L 0 1 0 0 1 1 0 1 (001001)^a 0 0 1 1 0 1 0 0 1 0 0 1 0 1 0 1 0 1 0 1 E> 0^inf", "`gapH`, 0 mod 3, entered in state E."),
    ("blockH2", "L 0 1 0 0 1 0 0 1 0 1 E> (101010)^a+1 1 0 1 0 1 1 0 1 0 1 0 1 0 1 1 0^inf",
     "L 0 1 0 0 1 1 0 1 0 0 1 (001001)^a+1 0 0 1 0 1 0 1 0 1 0 1 1 0 1 0 1 0 1 E> 0^inf", "`gapH`, 2 mod 3, entered in state E."),
    ("blockK1", "L 0 1 0 0 1 0 0 1 0 1 E> (101010)^a+1 1 0 1 1 1 0 1 0 1 0 1 1 0^inf",
     "L 0 1 0 0 1 1 0 1 0 0 1 (001001)^a+1 0 0 1 0 1 0 1 1 0 1 0 1 0 1 E> 0^inf", "`gapK`, 1 mod 3, entered in state E."),
    ("blockK2", "L 0 1 0 0 1 0 0 1 0 1 E> (101010)^a+1 1 0 1 0 1 1 1 0 1 0 1 0 1 1 0^inf",
     "L 0 1 0 0 1 1 0 1 0 0 1 0 (010010)^a 0 1 0 0 1 1 0 1 0 0 1 0 0 1 0 1 0 1 E> 0^inf", "`gapK`, 2 mod 3, entered in state E."),
]


def main():
    rules = {"end": END_RULES, "many": MANY_RULES}.get("".join(sys.argv[1:]), RULES)
    ths = [symtm.prove(M, name, a, b, doc=doc, rotate=True)[0] for name, a, b, doc in rules]
    text = symtm.rules_file("Machine", NS, ths, "The parts of the rule for one number, generated by "
                            "`py/number_rules.py`; do not edit by hand.")
    # one copy of `in_run` is a single `rfl` over 68 steps
    sys.stdout.write(text.replace("\nnamespace ", "\nset_option maxRecDepth 4000\n\nnamespace ", 1))


if __name__ == "__main__":
    main()
