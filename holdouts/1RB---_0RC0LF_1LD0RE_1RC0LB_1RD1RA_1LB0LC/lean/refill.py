"""Generate Refill.lean for 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC: the short round trips at the right end of
the tape (the "refill"), proved along the symbolic run of tools/py/bbtools/symtm.py.

usage: python3 refill.py > Refill.lean

Tapes are written left to right: `S>` is the head in state S on the next cell, `(w)^m` is m copies of w, `0^inf`
is the blank right end, L is any tape.  Each rule starts and ends with C on the first blank cell right of `11`,
the moment the machine turns at the right end.  The rules look at the run of `110` just before that `11`: its
parity and one or two cells to its left decide which rule applies, and every rule lengthens the run.
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tools", "py"))
from bbtools.symtm import prove, rules_file  # noqa: E402

M = "1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC"

RULES = [
    ('refill_even', 'L 0 0 (110110)^m 11 C> 0^inf', 'L 0 0 (110110)^m 110 11 C> 0^inf',
     'An even run of `110` after `00` grows by one `110` (12m+11 steps).'),
    ('refill_odd0', 'L 0 0 110 (110110)^m 11 C> 0^inf', 'L 1 0 (110110)^m+1 11 C> 0^inf',
     'An odd run of `110` after `00` grows by one `110` and the cell before its `0` becomes 1 (12m+17 steps).'),
    ('refill_odd1', 'L 1 110 (110110)^m 11 C> 0^inf', 'L 0 (110110)^m+1 11 C> 0^inf',
     'An odd run of `110` after a 1 grows by one `110` and that 1 becomes 0 (12m+15 steps).'),
    ('refill3', 'L 110 110 0 (110110)^m 11 C> 0^inf', 'L 110 0 (110110)^m+2 11 C> 0^inf',
     'The three rules in a row: the last `110` left of the separating 0 moves into the run, which grows by four '
     '(36m+55 steps).'),
]

DOC = """# Refill rules of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC

Short round trips at the right end of the tape. With C on the blank cell after `11`, the machine sweeps left over the
run of `110` before it, one or two cells past it, and back, and the run is one `110` longer. Which of the three
cases applies depends on the parity of the run and the cells left of it; together they take one `110` from the left
of the separating `0` into the run and add four (`refill3`). Over the first 3,000,000 steps, 642 of the 716 turns at
the right end are one of these three rules; the other 74 are long sweeps to the left end.

Written by `bbtools.symtm.prove` (the trace of a symbolic run, checked by the kernel), from `refill.py`."""

if __name__ == "__main__":
    thms = []
    for name, a, b, doc in RULES:
        txt, _ = prove(M, name, a, b, doc=doc, rotate=True, count_first=True)
        thms.append(txt)
    print(rules_file("Machine", "H29687", thms, DOC), end="")
