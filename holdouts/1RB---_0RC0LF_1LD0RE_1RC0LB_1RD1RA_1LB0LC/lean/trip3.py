"""Generate TripRules3.lean for 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC: the start-up of a cycle as one rule, and
the steps of the transfer back.

usage: python3 trip3.py > TripRules3.lean
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tools", "py"))
from bbtools.symtm import prove  # noqa: E402

M = "1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC"

RULES = [
    ('startup',
     'L 1 1 1 0 (110110)^j+1 1 1 1 0 (110110)^i+1 1 1 1 0 (110110)^k+1 1 1 1 0 (110110)^x+1 1 1 0 1 1 0 1 1 1 B> '
     '0 1 (001001)^n+2 001 0^inf',
     'L 1 1 1 0 (110110)^j 1 1 0 1 1 B> 0 1 (001001)^i+1 001 0 (001001)^k+2 001 0 (001001)^x+3 001 '
     '0 1 (001001)^n+2 001 0^inf',
     'The start-up of a cycle. After the turnaround the counter is the only entry right of the boundary. About '
     'thirty short trips later the three nearest blocks of the list on the left have become the new front and '
     'the two entries of the list on the right, the fourth block has lost one `110`, and the counter is '
     'unchanged: the boundary shape of the conveyor step.'),
    ('shift', 'L 1 1 D> 0 1 (001001)^u+1 1 (001001)^v+1 0 (001001)^w+1 001 R',
     'L 1 (110110)^u+1 110 1 1 D> 0 1 (001001)^v+1 1 (001001)^w+1 R',
     'One step of the transfer back, when the list on the left has run out: the entry `(001)^(2u+2)` at the '
     'boundary becomes the block `1 (110)^(2u+3)` on the left, and the next entry `(001)^(2w+3)` loses one `001` '
     'and gets the marker `1` in front. The entries are not compared.'),
    ('tend', 'L 1 1 D> 0 1 (001001)^u+1 1 (001001)^v+1 0^inf',
     'L 1 (110110)^u+2 0 110 (110110)^v 1 1 C> 0^inf',
     'The end of the transfer back: the last two entries. The first becomes a block on the left, the second the '
     'seed of the new counter, and the head is at the right end: the shape of the refill.'),
    ('refill_tail0', 'L 1110 110 0 110 (110110)^m 11 C> 0^inf',
     'L 1 1 1 B> 0 1 (001001)^m+2 001 0^inf',
     'The end of the refill (`refill_tail` of `TripRules2.lean`) with nothing assumed left of the `1110`.'),
    ('term_turn', 'L 1 1 D> 0 1 (001001)^u+1 1 (001001)^v+1 0 1 0 0 1 R',
     'L 1 (110110)^u+1 110 1 (110110)^v+1 1 1 C> 0 0 1 R',
     'The transfer back reaches the end of the list while the counter is not empty: the two entries at the '
     'boundary become blocks on the left, the `0 1` before the counter is used up, and the head is on the counter. '
     'The complementing pass to the left starts here.'),
]

DOC = """# The start-up of a cycle of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC, and the transfer back

Written by `bbtools.symtm.prove` (the trace of a symbolic run, checked by the kernel), from `trip3.py`."""

if __name__ == "__main__":
    thms = []
    for name, a, b, doc in RULES:
        txt, _ = prove(M, name, a, b, doc=doc, rotate=True, count_first=True)
        thms.append(txt)
    print(f"import Machine\n\n/-! {DOC} -/\n\nnamespace H29687\n\nopen TM\n\n"
          + "\n".join(thms) + "\nend H29687\n", end="")
