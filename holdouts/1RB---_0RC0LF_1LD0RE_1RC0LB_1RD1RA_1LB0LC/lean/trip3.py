"""Generate TripRules3.lean for 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC: the start-up of a cycle as one rule.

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
]

DOC = """# The start-up of a cycle of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC

Written by `bbtools.symtm.prove` (the trace of a symbolic run, checked by the kernel), from `trip3.py`."""

if __name__ == "__main__":
    thms = []
    for name, a, b, doc in RULES:
        txt, _ = prove(M, name, a, b, doc=doc, rotate=True, count_first=True)
        thms.append(txt)
    print(f"import Machine\n\n/-! {DOC} -/\n\nnamespace H29687\n\nopen TM\n\n"
          + "\n".join(thms) + "\nend H29687\n", end="")
