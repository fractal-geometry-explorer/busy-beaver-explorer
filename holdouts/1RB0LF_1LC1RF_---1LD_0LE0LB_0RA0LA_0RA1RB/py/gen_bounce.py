"""Writes lean/BounceRules.lean: the pieces of one bounce of a reset of 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB,
each proved from a symbolic trace by bbtools.symtm.prove (Lean checks them).
usage: python3 py/gen_bounce.py > lean/BounceRules.lean

Words: x = 0 1 1, z = 0 1 0 1 1 1 1.  At the start of a bounce B is on the blank cell right of the tape, which ends
`... t 0 1 V 0 1` (t the word left of the cursor `0 1`, V the words right of it).  The left sweep (state D) crosses
V from right to left, writing x as `1 1 0` and z as `1 1 0 1 1 0 0` one cell further right; at the cursor the head
turns, and the right sweep (A, then B) writes the words back.  Bounce.lean, Park.lean, Steps.lean and PP.lean
compose the pieces."""
import os
import sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../tools/py"))
from bbtools.symtm import prove, rules_file

M = "1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB"
RULES = [
    ("b_end", "the right end: B turns into D", "L 0 1 B> 0^inf", "L D> 0 1 1 0^inf"),
    ("b_xl", "D crosses x^n to the left", "L (011)^n D> 0 R", "L D> 0 (110)^n R"),
    ("b_zl", "D crosses z to the left", "L 0 1 0 1 1 1 1 D> 0 R", "L D> 0 1 1 0 1 1 0 0 R"),
    ("b_ml", "D crosses the word `0 1 1 1` (partial -1) to the left", "L 0 1 1 1 D> 0 R", "L D> 0 1 1 0 0 R"),
    ("b_curx", "the cursor eats an x", "L 0 1 1 0 1 D> 0 R", "L 0 1 0 1 1 0 A> R"),
    ("b_curz", "the cursor eats a z", "L 0 1 0 1 1 1 1 0 1 D> 0 R", "L 0 1 0 1 1 1 0 1 1 0 A> R"),
    ("b_ap", "A writes back the partial x^p z", "L 0 A> (110)^p 1 1 0 1 1 0 0 R", "L (011)^p 0 1 1 0 1 1 0 1 B> R"),
    ("b_am", "A writes back the partial -1", "L 0 A> 1 1 0 0 R", "L 0 1 1 0 1 B> R"),
    ("b_b0", "B writes back a block z", "L 1 B> 1 1 0 1 1 0 0 R", "L 1 0 1 1 1 1 0 1 B> R"),
    ("b_b1", "B writes back a block x z", "L 1 B> 1 1 0 1 1 0 1 1 0 0 R", "L 1 0 1 1 1 1 0 1 1 0 1 B> R"),
    ("b_b2", "B writes back a block x^(k+2) z", "L 1 B> (110)^k+2 1 1 0 1 1 0 0 R",
     "L 1 0 1 1 1 (101)^k 1 0 1 1 0 1 1 0 1 B> R"),
    ("b_c0", "B at the end of an empty counter", "L 1 B> 1 1 0^inf", "L 1 1 1 B> 0^inf"),
    ("b_c1", "B writes back a counter x", "L 1 B> 1 1 0 1 1 0^inf", "L 1 0 1 1 1 1 0 1 B> 0^inf"),
    ("b_c2", "B writes back a counter x^(k+2)", "L 1 B> (110)^k+2 1 1 0^inf", "L 1 0 1 1 1 (101)^k 1 0 1 1 0 1 B> 0^inf"),
    ("b_prex", "a whole bounce with only x right of the cursor, which eats an x",
     "L 0 1 1 0 1 (011)^n 0 1 B> 0^inf", "L 0 1 0 1 (101)^n 1 0 1 1 0 1 B> 0^inf"),
    ("b_prez", "a whole bounce with only x right of the cursor, which eats a z",
     "L 0 1 0 1 1 1 1 0 1 (011)^n 0 1 B> 0^inf", "L 0 1 0 1 1 1 0 1 (101)^n 1 0 1 1 0 1 B> 0^inf"),
    ("b_rstart", "the start of a reset: after the right sweep B meets the last digit, 1",
     "L 1 B> 1 0 0 1 1 0^inf", "L 1 1 0 1 0 1 1 0 1 B> 0^inf"),
    ("b_lend", "the end of a reset: D reaches the left end", "0^inf 0 1 D> 0 R", "0^inf D> 0 1 1 0 R"),
    ("b_restart", "after the counter ran out: a new cursor starts in the digit left of `0 1 1 1`",
     "L 1 0 1 1 1 B> 0^inf", "L 1 0 1 0 1 1 0 1 B> 0^inf"),
    ("b_curP", "the cursor meets an old cursor `0 1` (a park) with x^r and a z left of it, and eats them all",
     "L 0 1 0 1 1 1 1 (011)^r 0 1 0 1 D> 0 R", "L 0 1 0 1 1 0 1 1 (011)^r 0 1 1 0 A> R"),
    ("b_curPm", "the cursor meets an old cursor with the partial -1, `0 1 0 1 1 1`, and eats it",
     "L 0 1 0 1 1 1 0 1 D> 0 R", "L 0 1 0 1 1 0 1 1 0 A> R"),
    ("b_pass", "D passes a park right next to the cursor and the older park under it (two old cursors with x^r between)",
     "L 0 1 (011)^r 0 1 0 1 D> 0 R", "L D> 0 1 1 (011)^r 0 1 1 0 R"),
]
if __name__ == "__main__":
    thms = []
    for name, doc, a, b in RULES:
        txt, fin = prove(M, name, a, b, doc=doc, rotate=True)
        print(f"-- {name}: {fin}", file=sys.stderr)
        thms.append(txt)
    print(rules_file("Machine", "H140963", thms,
                     "# 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB: the pieces of a bounce\n\nWritten by "
                     "`py/gen_bounce.py` (`bbtools.symtm.prove`); every theorem is a chain of `rfl` steps and shift "
                     "rules."), end="")
