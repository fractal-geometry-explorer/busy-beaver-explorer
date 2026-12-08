"""Generate TripRules.lean (the one-block runs used by Trip.lean) for 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC: one conveyor round trip over a list of any
length (the rightward pass, the turn at the counter, the leftward sweep back to the boundary).

usage: python3 trip.py > TripRules.lean

The one-block runs are proved by `bbtools.symtm.prove` (tapes written left to right, `S>` the head, `(w)^m` m
copies, `0^inf` the blank right end, L and R any tape); the list is handled by induction in the Lean text below.
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tools", "py"))
from bbtools.symtm import prove  # noqa: E402

M = "1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC"

RULES = [
    ('trip_start', 'L 1 1 B> 0 1 (001001)^y 001 0001 (001001)^q+1 0001 R',
     'L 1 1 1 0 (110110)^y 1 1 0 1 1 0 1 1 1 0 1 (101101)^q D> 0 1 0 0 1 1 R',
     'From the boundary: the odd front entry `0 1 (001)^(2y+1)` and the first entry `0001 (001)^(2q+2)` are '
     'crossed; the head carries `010011` into the next entry.'),
    ('trip_entry', 'L D> 0 1 0 0 1 1 (001001)^q+1 0001 R',
     'L 1 0 1 1 0 1 1 1 0 1 (101101)^q D> 0 1 0 0 1 1 R',
     'One even entry on the way right (the zig-zag: E right, B left, D right), 18q+24 steps.'),
    ('trip_turn_even', 'L D> 0 1 0 0 1 1 (001001)^q+1 0 1 (001001)^n+1 0^inf',
     'L 1 0 1 D> 1 1 0 0 0 1 0 0 1 0 0 (100100)^q 1 0 1 0 0 1 (001001)^n 0^inf',
     'The last entry and the turn at an even counter, which loses one `001`.'),
    ('trip_turn_odd', 'L D> 0 1 0 0 1 1 (001001)^q+1 0 1 (001001)^n+1 001 0^inf',
     'L 1 0 1 D> 1 1 0 0 0 1 0 0 1 0 0 (100100)^q 1 0 1 0 0 1 (001001)^n 001 0^inf',
     'The same at an odd counter.'),
    ('trip_back', 'L 1 0 1 1 1 0 1 1 0 1 (101101)^m D> 1 1 0 0 0 1 0 0 1 0 0 R',
     'L D> 1 1 0 0 0 1 0 0 1 0 0 (100100)^m 1 0 0 0 1 0 0 1 0 0 R',
     'One entry on the way back left, 6m+10 steps.'),
    ('a_start', 'L 1 1 B> 0 1 (001001)^x+1 001 1 (001001)^y+1 0001 R',
     'L 1 1 0 (011011)^x+1 0 1 1 0 1 1 1 0 1 (101101)^y D> 0 1 0 0 1 1 R',
     'The other kind of round trip starts with a marker `1` after the front entry `a^(2x+3)`; the marked entry '
     '`a^(2y+2)` is crossed like the others.'),
    ('a_arrive', 'L 1 1 0 (011011)^x 0 1 1 0 1 1 0 1 D> 1 1 0 0 0 1 0 0 1 0 0 R',
     'L 1 1 B> 0 1 (001001)^x+1 001 0001 0 0 1 0 0 R',
     'Its end: back at the boundary the marker has become `0001`.'),
    ('turn_t', 'L 110110 1110 110 (110110)^x 1 1 1 0 (110110)^y 1 1 0 1 D> 1 1 0 0 0 1 0 0 1 0 0 R',
     'L 1 1 0 1 1 B> 0 1 (001001)^x+1 001 1 (001001)^y+1 0001 0 0 1 0 0 R',
     'The end of a round trip of the first kind: the head goes on left over the front entry `a^(2y+1)` and the last '
     'complemented entry `1110 (110)^(2x+1) 11`, turns in the entry before it, and comes back to the new boundary. '
     'The complemented entry is now the front `a^(2x+3)`, the old front the marked entry `a^(2y+2)`.'),
]

DOC = """# One conveyor round trip of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC, for a list of any length

Right of the boundary the tape is `0 1 a^(2y+1)` (the front entry, odd), then entries `0001 a^(2q+2)` (even), the last
one followed by the counter `0 1 a^n` (a = 001). `round_trip_even` / `round_trip_odd` (by the parity of the counter)
prove for every list of middle entries that the head goes right over all entries (`trip_start`, then `trip_entry`
once per entry, by induction: `seqRU`), turns at the counter, which loses one `001` (`trip_turn_*`), and sweeps
back left over all entries (`trip_back` once per entry: `seqL'` of `TM.ListFrame`) to the cell right of the front
entry, in state D. Each entry `a^(2q+2)` is now `(100100)^q 1000100100` (the first `q` and the middle ones) and
the last `(100100)^r 101001`; the next round trip starts from there. What the machine does from that point on (the
turn near the boundary) is not part of this file.

The one-block runs are written by `bbtools.symtm.prove` (the trace of a symbolic run, checked by the kernel); the
list induction is written by hand, in `trip.py`."""



if __name__ == "__main__":
    thms = []
    for name, a, b, doc in RULES:
        txt, _ = prove(M, name, a, b, doc=doc, rotate=True, count_first=True)
        thms.append(txt)
    print(f"import Machine\n\n/-! {DOC} -/\n\nnamespace H29687\n\nopen TM\n\n"
          + "\n".join(thms) + "\nend H29687\n", end="")
