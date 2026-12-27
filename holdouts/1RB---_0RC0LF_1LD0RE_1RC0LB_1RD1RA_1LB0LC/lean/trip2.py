"""Generate TripRules2.lean for 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC: the one-block runs of the conveyor step next to
0-entries and of the step at a block of 0-entries (`Ext.lean`).

usage: python3 trip2.py > TripRules2.lean
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tools", "py"))
from bbtools.symtm import prove  # noqa: E402

M = "1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC"

RULES = [
    ('turn_z', 'L 1110 1110 110 (110110)^x 1 1 1 0 (110110)^y 1 1 0 1 D> 1 1 0 0 0 1 0 0 1 0 0 R',
     'L 1 1 1 B> 0 1 (001001)^x+1 001 1 (001001)^y+1 0001 0 0 1 0 0 R',
     'The same turn when the entry before the carried one is a 0-entry `1110` and another `1110` precedes it: both '
     'are used up, and `1 1 1` is left at the boundary.'),
    ('turn_e', 'L 1110 1 1 1 1 0 (110110)^y 1 1 0 1 D> 1 1 0 0 0 1 0 0 1 0 0 R',
     'L 1 1 1 B> 0 1 001 1 (001001)^y+1 0001 0 0 1 0 0 R',
     'The turn when nothing is left to carry (`1110 1` before the boundary `1 1`): the `1110` is used up and the '
     'new front entry is a single `001`.'),
    ('start0', 'L 1 1 B> 0 1 001 1 (001001)^y+1 0001 R',
     'L 1 1 0 0 1 1 0 1 1 1 0 1 (101101)^y D> 0 1 0 0 1 1 R',
     'The other kind of round trip when the front entry is a single `001`.'),
    ('arrive0', 'L 1 1 0 0 1 1 0 1 1 1 0 1 (101101)^y 1 0 1 D> 1 1 0 0 0 1 0 0 1 0 0 R',
     'L 1 1 B> 0 1 001 0001 (001001)^y+1 0001 0 0 1 0 0 R',
     'Its end: the marker has become `0001`.'),
    ('turn_one', 'L D> 0 1 0 0 1 1 (001001)^q+1 0 1 001 0^inf',
     'L 1 0 1 D> 1 1 0 0 0 1 0 0 1 0 0 (100100)^q 1 0 1 0^inf',
     'The last entry and the turn at a counter of one `001`: the head still comes back.'),
    ('turn_zero', 'L D> 0 1 0 0 1 1 (001001)^q+1 0 1 0^inf',
     'L 1 0 1 D> 1 1 0 0 0 1 0 0 1 0 0 (100100)^q 1 0^inf',
     'The same with no counter left: the `0 1` after the last entry is used up.'),
    ('last_head', 'L D> 0 1 0 0 1 1 (001001)^r+1 0^inf',
     'L 1 0 110 110 0 110 (110110)^r 11 C> 0^inf',
     'The last pass when nothing follows the last entry: the entry becomes the seed of the new counter, '
     '`0 (110)^(2r+1) 11`, and the head stays at the right end.'),
    ('refill3o', 'L 110 110 0 110 (110110)^m 11 C> 0^inf',
     'L 110 0 110 (110110)^m+2 11 C> 0^inf',
     'One refill step at an odd counter: the entry on the left loses one `110`, the counter gains four.'),
    ('refill_tail', 'L 110 1110 110 0 110 (110110)^m 11 C> 0^inf',
     'L 110 1 1 1 B> 0 1 (001001)^m+2 001 0^inf',
     'The end of the refill: the last `110` of the entry and its `1110` are used up and the head is at the '
     'boundary `1 1` with the counter as the only entry on the right.'),
]

DOC = """# More turns of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC near the boundary

The turns and round-trip ends that `Ext.lean` needs when 0-entries `1110` stand left of the boundary. Written by
`bbtools.symtm.prove` (the trace of a symbolic run, checked by the kernel), from `trip2.py`."""

if __name__ == "__main__":
    thms = []
    for name, a, b, doc in RULES:
        txt, _ = prove(M, name, a, b, doc=doc, rotate=True, count_first=True)
        thms.append(txt)
    print(f"import Machine\n\n/-! {DOC} -/\n\nnamespace H29687\n\nopen TM\n\n"
          + "\n".join(thms) + "\nend H29687\n", end="")
