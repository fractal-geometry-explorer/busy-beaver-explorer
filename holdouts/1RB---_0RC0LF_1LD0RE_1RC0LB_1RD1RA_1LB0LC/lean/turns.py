"""Generate Turns.lean for 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC: the rightward zig-zag over a 0-entry, and the turn at the right end when the counter has run out (the hand-over from the conveyor to the refill).

usage: python3 turns.py > Turns.lean

Tapes are written left to right: `S>` is the head in state S on the next cell, `(w)^m` is m copies of w, `0^inf` is
the blank right end, L and R are any tapes.
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tools", "py"))
from bbtools.symtm import prove, rules_file  # noqa: E402

M = "1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC"

RULES = [
    ('zero_entry_A', 'L D> 0 1 0 0 1 1 0001 R', 'L 1 0 1 1 0 1 1 1 0 1 A> R',
     'The zig-zag (`trip_entry`, D carrying `010011`) meets a 0-entry `0001`: it crosses it in 12 steps and arrives in '
     'state A, the only state that can halt, on the first cell after the entry. Every entry and the counter start '
     'with 0, so A reads 0 there and goes on in B (`zero_entry_B`).'),
    ('zero_entry_B', 'L D> 0 1 0 0 1 1 0001 0 R', 'L 1 0 1 1 0 1 1 1 0 1 1 B> R',
     'The same with the 0 that follows: A writes 1 and the head goes on right in B (13 steps).'),
    ('exhaust_one', 'L 1 0 1 1 1 0 1 1 0 1 (101101)^q D> 0 1 0 0 1 1 (001001)^r+1 0 1 001 0^inf',
     'L 1 0 (011011)^q 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 (110110)^r 1 1 0 1 1 0 1 1 C> 0^inf',
     'The rightward pass reaches the counter when it holds a single `001`: instead of the turn of `trip_turn_odd`, '
     'the last entry (crossed entry `q` on the left, last entry `a^(2r+2)`) and the counter are complemented and the '
     'head stops at the right end in C, where the refill bounces start (24q+42r+117 steps).'),
    ('exhaust_zero', 'L 1 0 1 1 1 0 1 1 0 1 (101101)^q D> 0 1 0 0 1 1 (001001)^r+1 0 1 0^inf',
     'L 1 0 1 (110110)^q 1 1 0 1 1 0 1 1 0 1 1 0 1 (110110)^r 1 1 0 1 1 0 1 1 C> 0^inf',
     'The same when the counter is empty (18r+26 steps).'),
]

DOC = """# A 0-entry in the zig-zag, and the turn into the refill, for 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC

Two pieces of the cycle map next to the conveyor round trip of `Trip.lean`:

* `zero_entry_A`, `zero_entry_B`: the rightward zig-zag over the restored list meets a 0-entry `0001` (an entry with
  no `001`). It crosses it and arrives in state A, reading the first cell after the entry, which is always 0, and
  goes on in B. The zig-zag is in this state at the start of every entry (`trip_entry` starts 6 steps earlier, with
  D on the carried `010011`), so a 0-entry is crossed like the others; `trip_entry` alone needs at least one `001`.
* `exhaust_one`, `exhaust_zero`: the rightward pass arrives at a counter of one `001` or none. The machine does not
  turn back as in `trip_turn_odd` / `trip_turn_even`; it complements the last entry and the counter and stops at
  the right end in C on blank tape, the shape where the refill bounces (`Refill.lean`) start.

Written by `bbtools.symtm.prove` (the trace of a symbolic run, checked by the kernel), from `turns.py`."""

if __name__ == "__main__":
    thms = []
    for name, a, b, doc in RULES:
        txt, _ = prove(M, name, a, b, doc=doc, rotate=True, count_first=True)
        thms.append(txt)
    print(rules_file("Machine", "H29687", thms, DOC), end="")
