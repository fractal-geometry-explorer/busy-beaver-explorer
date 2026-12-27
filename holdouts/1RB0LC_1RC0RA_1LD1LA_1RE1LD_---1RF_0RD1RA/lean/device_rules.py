"""Generate DeviceRules.lean for 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA: a trip into a word with blocks of every length
(phase 1: the scan stays inside the word).  Proved along the symbolic run of tools/py/bbtools/symtm.py.

usage: python3 device_rules.py > DeviceRules.lean

A descent past a block of u >= 2 cells leaves the clock `1 0 1 0 1^(u-2) 0 (10)^j`: floor((u-2)/4) digits `1111` and a
remainder of (u-2) mod 4 ones.  The overflow rules say how a full clock lets the head out, for each remainder.
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tools", "py"))
from bbtools.symtm import prove, rules_file  # noqa: E402

M = "1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA"

RULES = [
    ('descend_r1', 'L 1 0 (1111)^m 1 1 1 0 (11)^j A> 1 R', 'L A> 1 1 0 1 0 (1111)^m 1 0 (10)^j R',
     'Past a block of 4m+3 cells, the last block having 2j+1: the scan goes on into the word on the left, and the block '
     'becomes the clock `1 0 1 0 (1111)^m 1 0 (10)^j` (m digits at zero, remainder 1).'),
    ('descend_r2', 'L 1 0 (1111)^m 1 1 1 1 0 (11)^j A> 1 R', 'L A> 1 1 0 1 0 1 (1111)^m 1 0 (10)^j R',
     'Past a block of 4m+4 cells: the clock `1 0 1 0 1 (1111)^m 1 0 (10)^j` (m digits, remainder 2).'),
    ('descend_r3', 'L 1 0 (1111)^m 1 1 1 1 1 0 (11)^j A> 1 R', 'L A> 1 1 0 1 0 1 (1111)^m 1 1 0 (10)^j R',
     'Past a block of 4m+5 cells (any odd last block; `descend` of TripRules has the last block 4n+1): remainder 3.'),
    ('descend_r0', 'L 1 0 (1111)^m 1 1 1 1 1 1 0 (11)^j A> 1 R', 'L A> 1 1 0 1 0 1 (1111)^m 1 1 1 0 (10)^j R',
     'Past a block of 4m+6 cells: the clock `1 0 1 0 1 (1111)^m 1 1 1 0 (10)^j` (m+1 digits, remainder 0).  A block of '
     'two cells is `descend_two` of TripRules (no digit).'),
    ('c_bounce', 'L 1 C> 1 R', 'L A> 1 1 R',
     'The word on the left answered C: the head bounces off the first cell of the clock and goes back into the word in A.'),
    ('over_r1', 'L B> 1 0 1 0 (1110)^m 1 0 (10)^j R', 'L 0 1 (1111)^m 0 1 0 (10)^j 1 B> R',
     'A full clock with remainder 1 (a block of 4m+3 cells): the block comes back two cells shorter, the rest are single 1s.'),
    ('over_r3', 'L B> 1 0 1 0 (1110)^m 1 1 1 0 (10)^j R', 'L 0 1 (1111)^m 1 1 1 1 0 (10)^j 1 B> R',
     'A full clock with remainder 3 (a block of 4m+5 cells, any j; `clk_over` of TripRules has j even): the block is '
     'restored.'),
    ('over_r0', 'L 1 B> 1 0 1 0 (1110)^m 0 1 0 (10)^j R', 'L 1 0 1 (1111)^m 1 0 1 0 (10)^j 1 B> R',
     'A full clock with remainder 0 (a block of 4m+2 cells) and at least one `1 0` after it: the block is restored.'),
    ('over_r0_end', 'L 1 B> 1 0 1 0 (1110)^m 0 R', 'L 1 0 1 (1111)^m 0 1 1 C> R',
     'The same with nothing after it (the last block was a single 1): the head leaves in C, the block is one cell shorter and a block of two follows.'),
    ('over_r2', 'L 1 B> 1 0 1 0 (1110)^m 1 1 0 1 0 (10)^j R', 'L 1 1 0 1 (0101)^m 0 1 0 1 0 (10)^j 1 B> R',
     'A full clock with remainder 2 (a block of 4m+4 cells) and at least one `1 0` after it: the block falls apart into '
     'single 1s and the word on the left gets one more cell.'),
    ('over_r2_end', 'L 1 B> 1 0 1 0 (1110)^m 1 1 0 R', 'L 1 0 1 (1111)^m 1 1 1 1 1 C> R',
     'The same with nothing after it: the head leaves in C and the block is one cell longer.'),
    ('visit_r1', 'L 1 0 (1111)^m 1 1 1 0 1 0 1 1 C> 0^inf', 'L A> 1 1 0 1 0 (1111)^m 1 0 1 0 1 0 0^inf',
     'A visit of the right end after a block of 4m+3 cells: the head crosses the block, which becomes the clock '
     '`1 0 1 0 (1111)^m 1 0 (10)^2`, and goes on into the word on the left.'),
    ('visit_r2', 'L 1 0 (1111)^m 1 1 1 1 0 1 0 1 1 C> 0^inf', 'L A> 1 1 0 1 0 1 (1111)^m 1 0 1 0 1 0 0^inf',
     'The same after a block of 4m+4 cells: the clock `1 0 1 0 1 (1111)^m 1 0 (10)^2`.'),
    ('visit_r3', 'L 1 0 (1111)^m 1 1 1 1 1 0 1 0 1 1 C> 0^inf', 'L A> 1 1 0 1 0 1 (1111)^m 1 1 0 1 0 1 0 0^inf',
     'The same after a block of 4m+5 cells: the clock `1 0 1 0 1 (1111)^m 1 1 0 (10)^2`.'),
    ('visit_r0', 'L 1 0 (1111)^m 1 1 1 1 1 1 0 1 0 1 1 C> 0^inf', 'L A> 1 1 0 1 0 1 (1111)^m 1 1 1 0 1 0 1 0 0^inf',
     'The same after a block of 4m+6 cells: the clock `1 0 1 0 1 (1111)^m 1 1 1 0 (10)^2`.'),
    ('left_even', '0^inf (11)^j 1 A> 1 R', '0^inf 1 0 (10)^j 1 B> R',
     'A single block of 2j+2 cells at the blank left end answers B; it falls apart into single 1s.'),
    ('left_odd', '0^inf (11)^j A> 1 R', '0^inf 1 1 (11)^j 0 D> R',
     'A single block of 2j+1 cells at the blank left end answers D: one cell longer, and a 0 on the last cell.'),
    ('d_two', 'L 0 D> 1 0 1 0 0 R', 'L 1 1 1 1 0 1 E> R',
     'An answer D on a crossed block of two cells (`descend_two`, no digit): F walks through it.'),
    ('e_two', 'L 0 1 E> 1 0 1 0 0 R', 'L 0 1 1 1 1 0 1 E> R', 'The same for an answer E.'),
    ('d_three', 'L 0 D> 1 0 1 0 1 0 (10)^j R', 'L 1 1 1 1 1 1 (11)^j 0 D> R',
     'An answer D on a crossed block of three cells (no digit, remainder 1): F walks through it and the last block.'),
    ('e_three', 'L 0 1 E> 1 0 1 0 1 0 (10)^j R', 'L 0 1 1 1 1 1 1 (11)^j 0 D> R', 'The same for an answer E.'),
    ('e_alt', 'L 1 E> 1 0 (10)^j R', 'L 1 1 (11)^j 0 D> R',
     'E over `1 0 (10)^j`: F fills the pairs and the head leaves in D.'),
]


def main():
    ths = [prove(M, name, a, b, doc=doc, rotate=True)[0] for name, a, b, doc in RULES]
    sys.stdout.write(rules_file("Machine", "H133770", ths, f"Clock rules for blocks of every length of {M}, generated by `device_rules.py`; do not edit by hand."))


if __name__ == "__main__":
    main()
