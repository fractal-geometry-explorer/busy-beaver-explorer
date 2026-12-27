"""Generate lean/Rules.lean for 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB: the sweep rules described in README.md, each proved along the symbolic run
(tools/py/bbtools/symtm.py: single steps by `rfl`, runs of a repeated word by `TM.cross_r` / `TM.cross_l`).

usage (from the repository root):  python3 holdouts/1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB/py/rules.py > holdouts/1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB/lean/Rules.lean

Each rule is given by its start configuration only; the end is where the symbolic run stops, just before the head
would read a cell of an unknown context (`L`, `R`) or the run needs to know whether a repeat count is 0.  Tapes are
written left to right: `S>` is the head in state S on the next cell, `(w)^n` is n copies of the word w, `0^inf` blank
tape, `L` and `R` any tape.
"""
import os
import re
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tools", "py"))
import bbtools.symtm as symtm  # noqa: E402
from bbtools.machine import Machine  # noqa: E402
from bbtools.symtm import Config, NeedSplit, TouchContext, prove, rules_file, step, try_cross, try_rotate  # noqa: E402


def run_to_edge(machine, start, max_moves=20000):
    """The configuration the symbolic run reaches from `start` just before it would need an unknown cell."""
    m = Machine.parse(machine)
    c = Config.parse(start)
    for _ in range(max_moves):
        last = c.copy()
        try:
            if try_cross(m, c) is None:
                c2 = c.copy()
                if try_rotate(c2) is not None and try_cross(m, c2) is not None:
                    c = c2
                    continue
                step(m, c)
        except (TouchContext, NeedSplit):
            return last
    raise RuntimeError(f"{start}: no edge after {max_moves} moves")


def main(machine, rules, doc, max_carry=3):
    symtm.MAX_CARRY = max_carry
    here = os.path.dirname(os.path.abspath(__file__))
    ns = re.search(r"^namespace (\S+)", open(os.path.join(here, "..", "lean", "Machine.lean")).read(), re.M).group(1)
    ths = []
    for name, start, text in rules:
        end = run_to_edge(machine, start)
        ths.append("set_option maxRecDepth 100000 in\n" + prove(machine, name, start, end, doc=f"{text}  `{start}` to `{end}`.", rotate=True,
                         count_first=True, max_seg=200)[0])
    sys.stdout.write(rules_file("Machine", ns, ths, doc))


MACHINE = '1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB'

RULES = [
    ('right_A',
     'L A> (01)^n R',
     'Rightward sweep: A turns `01` into `10`.'),
    ('right_B',
     'L B> (10)^n R',
     'Rightward sweep: B turns `10` into `01`.'),
    ('left_C',
     'L (01)^n C> 1 R',
     'Leftward sweep: C turns each `01` into `11`: a stretch `(01)^n` becomes a block of 2n ones.'),
    ('left_D',
     'L (10)^n D> 1 R',
     'Leftward sweep: D turns each `10` into `11`.'),
    ('left_C2',
     'L (10)^n C> 1 R',
     'Leftward sweep: C turns `10` into `01`.'),
    ('right_end',
     'L 0 A> 0^inf',
     'Right end, arrival in A: new cells, and D turns back.'),
    # The pair-list map (PAIR_LIST_MAP.md).  Pieces are 1^a 00 (10)^k.
    ('pair_01',
     'L A> 0 1 R',
     'Rightward sweep on `0 1`: the piece being built gains a `10` pair (k + 1).'),
    ('pair_slip',
     'L A> 1 0 R',
     'Rightward sweep on `1 0`: the `10` stretch slips by one cell, which finishes the piece and starts a new one.'),
    ('bounce',
     'L 0 0 1 0 (10)^n C> 1 R',
     'The bounce (k at least 1): C crosses the `10` stretch of the piece being built, adds a one to its block (a + 1) and A returns.'),
    ('bounce_k0',
     'L 0 0 C> 1 0 R',
     'The bounce with k = 0 and a 0 on the right: a + 1 and A returns.'),
    ('turn_k0',
     'L 0 0 C> 1 1 R',
     'With k = 0 and a 1 on the right there is no bounce: C adds a one to the block and enters it, a leftward sweep starts.'),
    ('pair_11',
     'L 0 0 1 0 (10)^n A> 1 1 R',
     'Rightward sweep on `1 1`: a bounce, a + 1, and the second cell becomes 0.'),
    ('pair_00',
     'L 0 0 1 0 (10)^n A> 0 0 R',
     'Rightward sweep on `0 0`: a bounce, a + 1, and the second cell becomes 1.'),
    ('walk4',
     'L (1111)^n C> 1 R',
     'Leftward sweep inside a block of ones: four cells at a time, `1111` becomes `0111`.'),
    ('enter_block',
     'L 1 0 0 D> 1 R',
     'Leftward sweep: D leaves the `10` stretch of a piece and C enters its block of ones.'),
    ('edge_0',
     'L 1 0 0 (10)^n 1 0 1 1 1 C> 1 R',
     'Leftward sweep, a = 0 mod 4, next piece with k at least 1: the last four ones become `1 0 1 0 1` and C enters the next block.'),
    ('edge_0_k0',
     'L 1 0 0 1 1 1 C> 1 R',
     'Leftward sweep, a = 0 mod 4, next piece with k = 0.'),
    ('edge_2',
     'L 1 0 0 (10)^n 1 0 1 C> 1 R',
     'Leftward sweep, a = 2 mod 4, next piece with k at least 1: the last two ones join the run on the left.'),
    ('edge_2_k0',
     'L 1 0 0 1 C> 1 R',
     'Leftward sweep, a = 2 mod 4, next piece with k = 0.'),
    ('odd_1',
     'L 0 0 (10)^n 1 0 C> 1 R',
     'An odd block, a = 1 mod 4: its last one is passed to the block on the left by a bounce and A sweeps right again.'),
    ('odd_3',
     'L 0 0 1 0 (10)^n 1 0 1 1 C> 1 R',
     'An odd block, a = 3 mod 4, next piece with k at least 2 (a near miss): C adds a one to the block on the left and enters it, so the defect moves one piece to the left.'),
    ('odd_3_k1',
     'L 1 0 0 1 0 1 1 C> 1 R',
     'An odd block, a = 3 mod 4, next piece with k = 1 (the nearest miss): D enters the block on the left.'),
    ('walk4_D',
     'L (1111)^n D> 1 R',
     'D inside a block of ones: four cells at a time, `1111` becomes `1011`.'),
    ('edge_D_0',
     'L 1 0 1 1 1 D> 1 R',
     'D at the left edge of a block, a = 0 mod 4, next piece with k at least 1: C goes on to the left.'),
    ('edge_D_0_k0',
     'L 0 0 1 1 1 D> 1 R',
     'D at the left edge of a block, a = 0 mod 4, next piece with k = 0: the head turns back to the right.'),
    ('edge_D_2',
     'L 1 0 1 D> 1 R',
     'D at the left edge of a block, a = 2 mod 4, next piece with k at least 1: C goes on to the left. (With k = 0, `0 0 1 D> 1`, the machine halts.)'),
    ('arrive_B_k0_a1_j0',
     'L 1 0 0 1 (1111)^m 0 0 1 B> 0^inf',
     'Arrival in state B at the right end, ending a = 1 mod 4, j = 0, piece before it with k = 0: the leftward sweep starts, C on the last one of the block of the piece before (the turn is over).'),
    ('arrive_B_k0_a1_j1',
     'L 1 0 0 1 (1111)^m 0 0 1 0 (10)^j 1 B> 0^inf',
     'Arrival in state B at the right end, ending a = 1 mod 4, j at least 1, piece before it with k = 0: the leftward sweep starts, C on the last one of the block of the piece before (the turn is over).'),
    ('arrive_B_k0_a3_j0',
     'L 1 0 0 1 1 1 (1111)^m 0 0 1 B> 0^inf',
     'Arrival in state B at the right end, ending a = 3 mod 4, j = 0, piece before it with k = 0: the leftward sweep starts, C on the last one of the block of the piece before (the turn is over).'),
    ('arrive_B_k0_a3_j1',
     'L 1 0 0 1 1 1 (1111)^m 0 0 1 0 (10)^j 1 B> 0^inf',
     'Arrival in state B at the right end, ending a = 3 mod 4, j at least 1, piece before it with k = 0: the leftward sweep starts, C on the last one of the block of the piece before (the turn is over).'),
    ('arrive_B_k1_a1_j0',
     'L 1 0 0 1 0 1 (1111)^m 0 0 1 B> 0^inf',
     'Arrival in state B at the right end, ending a = 1 mod 4, j = 0, piece before it with k = 1: the leftward sweep starts, C on the last one of the block of the piece before (the turn is over).'),
    ('arrive_B_k1_a1_j1',
     'L 1 0 0 1 0 1 (1111)^m 0 0 1 0 (10)^j 1 B> 0^inf',
     'Arrival in state B at the right end, ending a = 1 mod 4, j at least 1, piece before it with k = 1: the leftward sweep starts, C on the last one of the block of the piece before (the turn is over).'),
    ('arrive_B_k1_a3_j0',
     'L 1 0 0 1 0 1 1 1 (1111)^m 0 0 1 B> 0^inf',
     'Arrival in state B at the right end, ending a = 3 mod 4, j = 0, piece before it with k = 1: the leftward sweep starts, C on the last one of the block of the piece before (the turn is over).'),
    ('arrive_B_k1_a3_j1',
     'L 1 0 0 1 0 1 1 1 (1111)^m 0 0 1 0 (10)^j 1 B> 0^inf',
     'Arrival in state B at the right end, ending a = 3 mod 4, j at least 1, piece before it with k = 1: the leftward sweep starts, C on the last one of the block of the piece before (the turn is over).'),
    ('arrive_B_k2_a1_j0',
     'L 1 0 0 (10)^y 1 0 1 0 1 (1111)^m 0 0 1 B> 0^inf',
     'Arrival in state B at the right end, ending a = 1 mod 4, j = 0, piece before it with k at least 2: the leftward sweep starts, C on the last one of the block of the piece before (the turn is over).'),
    ('arrive_B_k2_a1_j1',
     'L 1 0 0 (10)^y 1 0 1 0 1 (1111)^m 0 0 1 0 (10)^j 1 B> 0^inf',
     'Arrival in state B at the right end, ending a = 1 mod 4, j at least 1, piece before it with k at least 2: the leftward sweep starts, C on the last one of the block of the piece before (the turn is over).'),
    ('arrive_B_k2_a3_j0',
     'L 1 0 0 (10)^y 1 0 1 0 1 1 1 (1111)^m 0 0 1 B> 0^inf',
     'Arrival in state B at the right end, ending a = 3 mod 4, j = 0, piece before it with k at least 2: the leftward sweep starts, C on the last one of the block of the piece before (the turn is over).'),
    ('arrive_B_k2_a3_j1',
     'L 1 0 0 (10)^y 1 0 1 0 1 1 1 (1111)^m 0 0 1 0 (10)^j 1 B> 0^inf',
     'Arrival in state B at the right end, ending a = 3 mod 4, j at least 1, piece before it with k at least 2: the leftward sweep starts, C on the last one of the block of the piece before (the turn is over).'),
]

if __name__ == "__main__":
    main(MACHINE, RULES, f"Sweep rules of {MACHINE}, generated by `py/rules.py`; do not edit by hand.", max_carry=3)
