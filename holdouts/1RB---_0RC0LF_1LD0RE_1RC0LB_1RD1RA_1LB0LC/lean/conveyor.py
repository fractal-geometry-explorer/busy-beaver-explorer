"""Generate Conveyor.lean for 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC: the pieces of one conveyor round trip,
proved along the symbolic run of tools/py/bbtools/symtm.py.

usage: python3 conveyor.py > Conveyor.lean

Tapes are written left to right: `S>` is the head in state S on the next cell, `(w)^m` is m copies of w, `0^inf`
is the blank right end, L and R are any tape.  Right of the boundary the list is `0 1 a^y b a^q b a^r ... 0 1 a^n`
with a = 001, b = 0001 (the restored list, then the counter a^n).  The rules here take every entry of the restored
list and the counter as even (the front entry y may be odd); the head goes right one entry at a time
(`conv_start_*`, then `conv_entry` once per entry, the zig-zag of two turns), turns at the counter, paying one
`001` (`conv_turn_*`), and sweeps back left one entry at a time (`conv_back`).
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tools", "py"))
from bbtools.symtm import prove, rules_file  # noqa: E402

M = "1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC"

# I(m), the shape between two entries on the way right:  L 1 0 1 1 0 0 (110110)^m 1 D> 0 1 0 0 0 1 R
RULES = [
    ('conv_start_even', 'L 1 1 B> 0 1 (001001)^y+1 0001 (001001)^q+1 0001 R',
     'L 1 1 0 0 (110110)^y+1 1 1 0 1 1 0 0 (110110)^q 1 D> 0 1 0 0 0 1 R',
     'From the boundary, B crosses an even front entry and the next entry and stops in the shape '
     '`1 0 1 1 0 0 (110110)^q 1 D> 0 1 0 0 0 1` (18y+6q+36 steps).'),
    ('conv_start_odd', 'L 1 1 B> 0 1 (001001)^y 001 0001 (001001)^q+1 0001 R',
     'L 1 1 1 0 (110110)^y 1 1 0 1 1 0 1 1 0 0 (110110)^q 1 D> 0 1 0 0 0 1 R',
     'The same with an odd front entry, which is closed off as `1110 (110)^(2y+2)`.'),
    ('conv_entry', 'L 1 0 1 1 0 0 (110110)^m 1 D> 0 1 0 0 0 1 (001001)^q+1 0001 R',
     'L 1 0 1 1 1 0 1 (101101)^m 1 0 1 1 0 1 1 0 0 (110110)^q 1 D> 0 1 0 0 0 1 R',
     'One entry on the way right: the zig-zag of two turns rewrites entry m as `1011101 (101101)^m 101` and '
     'leaves the next entry q in the same shape (12m+6q+24 steps).'),
    ('conv_turn_even', 'L 1 0 1 1 0 0 (110110)^m 1 D> 0 1 0 0 0 1 (001001)^q+1 0 1 (001001)^n+1 0^inf',
     'L 1 0 1 1 1 0 1 1 0 1 (101101)^m D> 1 1 0 0 0 1 0 0 1 0 0 (100100)^q 1 0 1 0 0 1 (001001)^n 0^inf',
     'The last entry before an even counter: the head turns at the counter, which loses one `001`, and comes '
     'back over the last entry.'),
    ('conv_turn_odd', 'L 1 0 1 1 0 0 (110110)^m 1 D> 0 1 0 0 0 1 (001001)^q+1 0 1 (001001)^n+1 001 0^inf',
     'L 1 0 1 1 1 0 1 1 0 1 (101101)^m D> 1 1 0 0 0 1 0 0 1 0 0 (100100)^q 1 0 1 0 0 1 (001001)^n 001 0^inf',
     'The same before an odd counter.'),
    ('conv_back', 'L 1 0 1 1 1 0 1 1 0 1 (101101)^m D> 1 1 0 0 0 1 0 0 1 0 0 R',
     'L D> 1 1 0 0 0 1 0 0 1 0 0 (100100)^m 1 0 0 0 1 0 0 1 0 0 R',
     'One entry on the way back left: D crosses an entry rewritten by `conv_entry` (6m+10 steps).'),
]

DOC = """# Conveyor pieces of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC

One conveyor round trip goes right from the boundary between the complemented list (left) and the restored list
(right) to the counter at the right end, and back. The rules here are its pieces for lists whose entries and counter
are even: `conv_start_even` / `conv_start_odd` at the boundary, then `conv_entry` once per entry (the invariant shape
`1 0 1 1 0 0 (110110)^m 1 D> 0 1 0 0 0 1` comes back after each entry), `conv_turn_even` / `conv_turn_odd` at the
counter, which pays one `001`, then `conv_back` once per entry on the way left. What happens back at the boundary,
and chaining the pieces over a list of any length (an induction on the list), are not proved here.

Written by `bbtools.symtm.prove` (the trace of a symbolic run, checked by the kernel), from `conveyor.py`."""

if __name__ == "__main__":
    thms = []
    for name, a, b, doc in RULES:
        txt, _ = prove(M, name, a, b, doc=doc, rotate=True, count_first=True)
        thms.append(txt)
    print(rules_file("Machine", "H29687", thms, DOC), end="")
