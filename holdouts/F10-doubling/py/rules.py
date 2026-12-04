"""Generate lean/RulesX.lean and lean/RulesY.lean: the step rules of the F10 doubled pair, each proved along a
symbolic run (tools/py/bbtools/symtm.py).  The list sweeps, the frame map and the equivalence are hand-written in
lean/Doubling.lean.

usage: python3 py/rules.py X > lean/RulesX.lean ; python3 py/rules.py Y > lean/RulesY.lean   (from this folder)

X = 1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA, Y = 1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA.
Tapes are written left to right: `S>` is the head in state S on the next cell, `(w)^n` the word w repeated n times,
`1^n` n ones, L and R any tape, 0^inf blank tape.
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tools", "py"))
from bbtools import symtm  # noqa: E402
from bbtools.symtm import prove, rules_file  # noqa: E402

symtm.MAX_CARRY = 6   # the tail units of X carry a five-cell word

X = "1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA"
Y = "1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA"

RULES = {
    "Y": [
        ("y_round_z", "L 0 1^a A> 0 1 1 0 0 R", "L 0 1^a 1 A> 0 0 0 1 R",
         "The last halving round, from a block of two."),
        ("y_round_s", "L 0 1^a A> 0 1^m+3 0 0 R", "L 0 1^a 1 A> 0 1^m+1 0 0 1 R",
         "One halving round: the block after the head loses two 1s, one to the block on its left, one past the gap."),
        ("y_even", "L 0 1^a A> 0 0 0 R", "L 1 0 C> 1 1^a 0 R",
         "The halving ends with nothing left: the separator before the left block becomes a 1 and the right sweep "
         "starts."),
        ("y_odd_z", "L 0 1 A> 0 1 0 0 R", "L A> 0 0 0 1 0 1 R",
         "The halving ends with one 1 left and the block on the left has one 1."),
        ("y_odd_s", "L 0 1^a 1 1 A> 0 1 0 0 R", "L A> 0 1^a 1 0 0 1 0 1 R",
         "The halving ends with one 1 left: it joins the next block on the right, and the halving moves one block "
         "left."),
        ("y_odd_end", "0^inf A> 0 1 0 0 R", "0^inf E> 0 1 0 1 0 1 R",
         "The same with no block on the left: the head reaches blank tape in E (a halting configuration)."),
        ("y_sweep1", "L C> 1^n 0 1 R", "L 1^n 1 0 C> R",
         "The right sweep crosses one block, moving its separator one cell right."),
        ("y_sweep_end", "L C> 0^inf", "L 1 D> 0^inf", "The right sweep reaches the end."),
        ("y_enter_z", "L 0 1 1 (01)^t 0 1 D> 0^inf", "L A> 0 0 0 1 0 (10)^t 1 0^inf",
         "From the record, when the last block longer than one is a block of two."),
        ("y_enter_s", "L 0 1^b+3 (01)^t 0 1 D> 0^inf", "L A> 0 1^b+1 0 0 1 0 (10)^t 1 0^inf",
         "From the record: the head goes left over the trailing blocks of one 1 and starts halving the last longer "
         "block."),
        ("y_enter_end", "0^inf (01)^t 0 1 D> 0^inf", "0^inf E> 0 1 0 (10)^t 1 0^inf",
         "From the record with only blocks of one 1: the head reaches blank tape in E (a halting configuration)."),
    ],
    "X": [
        ("x_round", "L 0 (11)^a E> 0 (11)^m+5 0 0 R", "L 0 (11)^a 1 1 E> 0 (11)^m+3 0 0 1 1 R",
         "Two halving rounds (one round of the other machine): the block loses four 1s, two to the left block, two "
         "past the gap."),
        ("x_even", "L 0 (11)^a E> 0 (11)^3 0 0 1 (11)^q 0 R", "L 1 1 0 (11)^a 1 1 1 1 0 A> 1 (11)^q 1 1 0 R",
         "The halving ends with nothing left: the left blocks are rebuilt and the right sweep starts."),
        ("x_odd", "L 0 (11)^a 1 1 E> 0 (11)^4 0 0 1 (11)^q 0 R",
         "L E> 0 (11)^a 1 1 1 1 1 1 0 0 1 0 1 1 (11)^q 1 1 0 R",
         "The halving ends with one pair left: it joins the next block on the right, and the halving moves one "
         "block left."),
        ("x_odd_end", "0^inf E> 0 (11)^4 0 0 1 (11)^q 0 R", "0^inf 1 D> 0 1 0 1 1 0 1 1 0 1 1 1 1 (11)^q 0 R",
         "The same with no block on the left: D reads 0, a halting configuration."),
        ("x_sweep1", "L A> 1 (11)^n 0 1 R", "L (11)^n 0 A> 1 1 R",
         "The right sweep crosses one block, moving its separator one cell left."),
        ("x_sweep_end", "L A> 1 1 0^inf", "L 1 1 A> 0^inf", "The right sweep reaches the end."),
        ("x_enter", "L 0 1 1 1 1 (11)^b (011)^t 0 1 1 A> 0^inf", "L E> 0 (11)^b+3 0 0 1 0 (110)^t 1 0^inf",
         "From the record: the head goes left over the trailing blocks of two 1s and starts halving the last longer "
         "block."),
        ("x_enter_end", "0^inf (011)^t 0 1 1 A> 0^inf", "0^inf 1 D> 0 1 0 1 (101)^t 1 0 1 0^inf",
         "From the record with only blocks of two 1s: D reads 0, a halting configuration."),
    ],
}


def main():
    which = sys.argv[1]
    only = sys.argv[2:] or None
    m = X if which == "X" else Y
    ns = "H25221" if which == "X" else "H78424"
    thms = []
    for name, start, end, doc in RULES[which]:
        if only and name not in only:
            continue
        text, fin = prove(m, name, start, end, doc=doc + f" `{start}` to `{end}`.", count_first=True, rotate=True, max_seg=40)
        thms.append(text)
    sys.stdout.write(rules_file("M" + ns[1:], ns, thms,
                                f"Step rules of {m} for the F10 doubling, generated by `py/rules.py` "
                                "(tools/py/bbtools/symtm.py); do not edit by hand. Each theorem holds for every value "
                                "of its variables and every tape L, R."))


if __name__ == "__main__":
    main()
