"""Generate CycleRules.lean for 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC: the short trips at the boundary between two
rounds, when a block of the list on the left goes over to the right.

usage: python3 cycle.py > CycleRules.lean
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tools", "py"))
from bbtools.symtm import prove  # noqa: E402

M = "1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC"

RULES = [
    ('open_block', 'L 110 1110 (110110)^j+1 11 C> 0 0 (001001)^u+1 001 0 001 R',
     'L 110 0 (110110)^j+2 110 1 1 D> 0 1 (001001)^u+1 1 R',
     'After a round, at a block of the list on the left: the head crosses the block and the first `110` of the next '
     'one, and comes back to the boundary. The two runs on the right are the ones before the round.'),
    ('open_block_0', 'L 110 1110 11 C> 0 0 (001001)^u+1 001 0 001 R',
     'L 110 0 110110 110 1 1 D> 0 1 (001001)^u+1 1 R',
     '`open_block` for the smallest block.'),
    ('move_block', 'L 110 0 (110110)^j+1 11 C> 0 0 001 R',
     'L 1 1 D> 0 1 (001001)^j+2 1 R',
     'After the next round: the opened block goes over to the right and becomes the first run at the boundary.'),
    ('first_bound', 'L 1 1 B> 0 1 (001001)^y+1 001 0 001 R',
     'L 1 1 D> 0 1 (001001)^y+2 1 R',
     'From the end of the start-up to the boundary shape of a round.'),
]

DOC = """# Short trips between two rounds of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC

Written by `bbtools.symtm.prove` (the trace of a symbolic run, checked by the kernel), from `cycle.py`."""

if __name__ == "__main__":
    thms = [prove(M, name, a, b, doc=doc, rotate=True, count_first=True)[0] for name, a, b, doc in RULES]
    print(f"import Machine\n\n/-! {DOC} -/\n\nnamespace H29687\n\nopen TM\n\n"
          + "\n".join(thms) + "\nend H29687\n", end="")
