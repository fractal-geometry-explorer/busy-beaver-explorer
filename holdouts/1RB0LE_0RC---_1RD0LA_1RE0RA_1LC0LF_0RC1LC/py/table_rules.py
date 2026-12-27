"""Generate lean/Pieces.lean: the pieces of one bounce (tools/py/bbtools/symtm.py: the symbolic run, proved step by step).
lean/Table.lean puts them together into the rule table of py/rules.py.

usage: python3 table_rules.py > ../lean/Pieces.lean

Tapes left to right, `S>` the head in state S on the next cell, `(1000)^c` c copies of `1000`, T, Y and R any tape, `0^inf` blank.
Three forms carry everything (R is what is still to come on the right):

    in     T 1 E> 1, 0 0 1 0 0 1 (1000)^c 1 0 0 1 R      the head stands on the last 1 of the left tape; a value c+1 was read
    outD   Y 0 1 0 1 1 1 1 1 0 1 D> R                    on the way out, ordinary bounce
    outB   Y 1 0 C> R                                    on the way out, after a flip
    outM   Y 0 1 1 1 1 1 1 0 1 D> R                      on the way out, just behind a marker <0>
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tools", "py"))
from bbtools import symtm  # noqa: E402

symtm.MAX_CARRY = 10
M = "1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC"
NS = "H36703"

IN = "E> 1 0 0 1 0 0 1"                     # the last 1 of the left tape, then the start of the `in` form
READ = "(1000)^c 1 0 0 1"
D = "0 1 0 1 1 1 1 1 0 1 D>"
V = f"{IN} {READ} R"

RULES = [
    # the right end, and what passes the head to the left
    ("start", "T 1 0 (1111)^c+1 1 0 1 1 E> 0^inf", f"T {IN} {READ} 0^inf", "The last value is read."),
    ("end_step", "T 0 1 0 1 0 1 1 E> 0^inf", "T 0 1 1 1 1 1 0 1 1 E> 0^inf", "End step: two last blocks of a single 1 become one of five."),
    ("start_turn", "T 1 0 (1111)^c+1 1 0 1 0 1 1 0 1 1 E> 0^inf", f"T {IN} 1 0 0 (0100)^c 0 1 0 0 1 1 0^inf",
     "The last value c+1 before a final `0 <0>` is read like c+2, with one more 1 on the right."),
    ("pass_value", f"T 1 0 (1111)^z+1 1 0 {V}", f"T {IN} (1000)^z 1 0 0 1 1 0 0 1 {READ} R", "Past a regular pair, a value with its separator 0."),
    ("pass_push", f"T 1 0 (1111)^x+1 1 0 (1111)^b+1 {V}", f"T {IN} (1000)^x 1 0 0 1 1 0 (0010)^b 0 0 1 0 0 1 {READ} R", "Push: past a value before a value on a separator place."),
    ("pass_marker", f"T 1 0 (1111)^z+1 1 0 1 0 (1111)^s+1 1 1 0 {V}", f"T {IN} 1 0 0 (0100)^z 0 1 0 0 1 0 (1000)^s 1 0 0 1 1 0 0 1 {READ} R",
     "Past the marker `<s+1>` with a value and a separator before it; the value counts one more."),
    ("pass_marker0", f"T 1 0 (1111)^z+1 1 0 1 0 1 1 0 {V}", f"T {IN} 1 0 0 (0100)^z 0 1 0 0 1 1 1 0 0 1 {READ} R", "The same for the marker `<0>`."),
    ("pass_zero_marker", f"T 1 0 1 0 1 0 (1111)^s+1 1 1 0 {V}", f"T {IN} 1 0 0 1 0 (1000)^s 1 0 0 1 1 0 0 1 {READ} R", "Past the marker `<s+1>` with the value 0 before it."),
    ("pass_zero_marker0", f"T 1 0 1 0 1 0 1 1 0 {V}", f"T {IN} 1 0 0 1 1 1 0 0 1 {READ} R", "The same for the marker `<0>`."),
    ("pass_bare", f"T 1 0 (1111)^x+1 1 0 (1111)^s+1 1 1 0 {V}", f"T {IN} (1000)^x 1 0 0 (1000)^s+1 1 0 0 1 1 0 0 1 {READ} R",
     "Past the marker `<s+1>` with a value right before it, no separator."),
    ("pass_bare0", f"T 1 0 (1111)^x+1 1 0 1 1 0 {V}", f"T {IN} (1000)^x 1 0 0 1 0 0 1 1 0 0 1 {READ} R", "The same for the marker `<0>`."),
    # where the head turns round
    ("turn_merge", f"T 1 0 1 0 {V}", f"T 1 1 1 1 1 (1111)^c {D} R", "Merge: the value on the left takes the value read."),
    ("turn_merge_blank", f"0^inf 1 0 {V}", f"0^inf 1 1 1 1 (1111)^c {D} R", "Merge at the left end of the tape."),
    ("turn_shift", f"T 1 0 1 0 (1111)^b+1 {V}", f"T 1 1 1 1 1 0 (1010)^b 1 0 1 (1111)^c {D} R", "Shift."),
    ("turn_shift_blank", f"0^inf 1 0 (1111)^b+1 {V}", f"0^inf 1 1 1 1 0 (1010)^b 1 0 1 (1111)^c {D} R", "Shift at the left end of the tape."),
    ("turn_marker", f"T 1 0 (1111)^s+1 1 {V}", f"T 1 (1010)^s+1 1 0 1 (1111)^c {D} R", "Marker step for `<s+1>`."),
    ("turn_marker0", f"T 1 0 1 {V}", f"T 1 1 0 1 (1111)^c {D} R", "Marker step for `<0>`."),
    ("turn_blank", f"0^inf {V}", "0^inf 1 0 1 1 1 1 (1010)^c 1 0 1 0 1 1 0 C> R", "Flip: the left end of the tape."),
    ("turn_block", f"0^inf (1111)^k 1 1 1 1 0 {V}", "0^inf 1 0 (1010)^k 1 0 1 0 1 1 1 1 (1010)^c 1 0 1 0 1 1 0 C> R", "Flip at a block `[4k+4]` at the left end."),
    ("turn_block4", f"0^inf 1 1 1 {V}", "0^inf 1 0 1 0 1 0 1 1 1 1 1 (1010)^c 1 0 1 0 1 1 0 C> R", "Flip at a block `[4]` with a value next to it."),
    ("turn_inner", f"T 1 0 1 0 (1111)^k 1 1 1 1 0 {V}", "T 1 0 1 1 0 (1010)^k 1 0 1 0 1 1 1 1 (1010)^c 1 0 1 0 1 1 0 C> R", "Flip at a block `[4k+4]` inside the wall."),
    # on the way out, ordinary bounce
    ("outD_value", f"Y {D} 1 0 0 1 {READ} R", f"Y 0 1 0 1 1 1 1 1 (1111)^c {D} R", "Past a regular pair."),
    ("outD_push0", f"Y {D} (1000)^b+1 1 0 0 1 1 0 0 1 R", "Y 0 1 0 1 1 1 1 1 0 1 (0101)^b+1 0 1 1 1 1 1 0 1 D> R", "Past a pushed pair, last value 1."),
    ("outD_push", f"Y {D} (1000)^b+1 1 0 0 1 (1000)^c+1 1 0 0 1 R", f"Y 0 1 0 1 1 1 1 1 0 1 (0101)^b 0 1 1 1 1 1 (1111)^c {D} R", "Past a pushed pair, last value at least 2."),
    ("outD_marker", f"Y {D} 0 (1000)^s+1 1 0 0 1 1 0 0 1 {READ} R", "Y 1 1 1 1 0 1 0 1 0 1 0 1 (1010)^s 1 0 1 0 1 1 1 1 (1010)^c 1 0 1 0 1 1 0 C> R",
     "Past the marker `<s+2>`: from here on the right part is flipped."),
    ("outD_marker1", f"Y {D} 0 1 0 0 1 1 0 0 1 {READ} R", "Y 1 1 1 1 0 1 0 1 0 1 0 1 1 1 1 1 (1010)^c 1 0 1 0 1 1 0 C> R", "Past the marker `<1>`."),
    ("outD_marker0", f"Y {D} 1 1 0 0 1 1 0 0 1 R", "Y 1 1 1 1 0 1 0 1 0 1 0 1 1 1 1 1 1 0 1 D> R", "Past the marker `<0>` before a value 1."),
    ("outD_marker0'", f"Y {D} 1 1 0 0 1 (1000)^c+1 1 0 0 1 R", f"Y 1 1 1 1 0 1 0 1 0 1 1 0 1 (1111)^c {D} R", "Past the marker `<0>` before a value of at least 2."),
    ("outD_bare", f"Y 1 {D} 0 0 0 (1000)^s 1 0 0 1 1 0 0 1 {READ} R", f"Y 1 0 {IN} 1 0 0 1 0 (1000)^s 1 0 0 1 1 0 0 1 {READ} R",
     "At a marker `<s+1>` without a separator the head goes back in, as if `0 0` stood before the marker."),
    ("outD_bare0", f"Y 1 {D} 0 0 1 1 0 0 1 {READ} R", f"Y 1 0 {IN} 1 0 0 1 1 1 0 0 1 {READ} R", "The same for the marker `<0>`."),
    ("outD_end", f"Y {D} 0^inf", "Y 0 1 0 1 1 1 1 1 0 1 1 E> 0^inf", "The right end."),
    ("outD_turn", f"Y {D} 1 0^inf", "Y 0 1 0 1 1 1 1 1 0 1 0 1 0 1 1 E> 0^inf", "The right end after a final `0 <0>`."),
    # behind a marker <0>
    ("outM_value", "Y 0 1 1 1 1 1 1 0 1 D> 1 0 0 1 (1000)^c+1 1 0 0 1 R", f"Y 0 1 1 1 1 1 1 (1111)^c+1 {D} R", "The value goes into the marker."),
    ("outM_value1", "Y 0 1 1 1 1 1 1 0 1 D> 1 0 0 1 1 0 0 1 R", f"Y 0 1 1 1 1 1 1 {D} R", "The same for the value 1."),
    ("outM_end", "Y 0 1 1 1 1 1 1 0 1 D> 0^inf", "Y 0 1 1 1 1 1 1 0 1 1 E> 0^inf", "The right end."),
    # on the way out after a flip
    ("outB_value", f"Y 1 0 C> 1 0 0 1 {READ} R", "Y 1 1 1 (1010)^c 1 0 1 0 1 1 0 C> R", "Past a regular pair: the value is flipped."),
    ("outB_marker", f"Y 1 0 C> 0 (1000)^s+1 1 0 0 1 1 0 0 1 {READ} R", "Y 1 0 (1010)^s+1 1 0 1 1 1 1 (1010)^c 1 0 1 0 1 1 0 C> R", "Past the marker `<s+2>`."),
    ("outB_marker1", f"Y 1 0 C> 0 1 0 0 1 1 0 0 1 {READ} R", "Y 1 0 1 0 1 1 1 1 (1010)^c 1 0 1 0 1 1 0 C> R", "Past the marker `<1>`."),
    ("outB_marker0", "Y 1 0 C> 1 1 0 0 1 1 0 0 1 R", "Y 1 1 1 1 1 0 1 0 1 1 0 C> R", "Past the marker `<0>` before a value 1."),
    ("outB_marker0'", "Y 1 0 C> 1 1 0 0 1 (1000)^c+1 1 0 0 1 R", "Y 1 1 1 1 (1010)^c+1 1 0 1 0 1 1 0 C> R", "Past the marker `<0>` before a value of at least 2."),
    ("outB_bare0", "Y 1 0 C> 0 0 1 1 0 0 1 1 0 0 1 R", f"Y 1 1 1 {D} R", "At a bare marker `<0>` before a value 1 the bounce goes on as an ordinary one."),
    ("outB_bare0'", "Y 1 0 C> 0 0 1 1 0 0 1 (1000)^c+1 1 0 0 1 R", f"Y 1 1 1 (1111)^c+1 {D} R", "The same before a value of at least 2."),
    ("first_bare", f"0^inf 1 0 1 1 1 1 1 0 1 0 1 1 0 C> 0 0 0 (1000)^s+1 1 0 0 1 1 0 0 1 R", f"0^inf 1 0 1 1 1 1 1 0 1 0 1 0 1 1 0 1 (1111)^s {D} 1 0 0 1 R",
     "At a bare marker `<s+2>` behind the flipped wall `0 1`: the bounce goes on as an ordinary one."),
    ("first_bare1", "0^inf 1 0 1 1 1 1 1 0 1 0 1 1 0 C> 0 0 0 1 0 0 1 1 0 0 1 R", "0^inf 1 0 1 1 1 1 1 0 1 0 1 0 1 0 1 1 1 1 1 1 0 1 D> 1 0 0 1 R", "The same for the marker `<1>`."),
    ("outB_end", "Y 1 0 C> 0^inf", "Y 1 0 1 1 E> 0^inf", "The right end."),
]


def main():
    ths = [symtm.prove(M, name, a, b, doc=doc, rotate=True, max_seg=60)[0] for name, a, b, doc in RULES]
    text = symtm.rules_file("Machine", NS, ths, "The pieces of one bounce, generated by `py/table_rules.py`; do not edit by hand.")
    sys.stdout.write(text.replace("\nnamespace ", "\nset_option maxRecDepth 4000\n\nnamespace ", 1))


if __name__ == "__main__":
    main()
