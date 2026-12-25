"""1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC--- runs the counter-list rule of 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---.

This table is the table of 1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA--- with the states A, B, C renamed to C, A, B (D, E, F
keep their names), so the program of that machine (its py/via_twin.py) is used unchanged with this table and this
start.  A sweep starts when the head is in D on the leftmost cell, reading 0; read in a mirror, the tape is then a
visit tape of the twin, and one sweep is one visit.

usage: python3 via_twin.py check [STEPS]        direct run to STEPS (default 3*10^6); every sweep compared with one
                                                visit of the twin and with its rule, counters.step
       python3 via_twin.py far DIGITS SECONDS   the twin's exact accelerated rule from this machine's state at step
                                                3*10^6: run to 10^DIGITS sweeps or SECONDS
       python3 via_twin.py list STEPS           the counter lists of the first sweep starts, nearest the head last
"""
import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PATH = os.path.join(HERE, "..", "..", "1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---", "py", "via_twin.py")
spec = importlib.util.spec_from_file_location("sibling_via_twin", PATH)
sib = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sib)
SIBLING, sib.M = sib.M, "1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---"
RENAME = [2, 0, 1, 3, 4, 5]     # the sibling's state (A..F) that is played here by state RENAME[i]


def same_table():
    a, b = sib.table(SIBLING), sib.table(sib.M)
    return all(b[(RENAME[q], r)] == (t and (t[0], t[1], RENAME[t[2]])) for (q, r), t in a.items())


if __name__ == "__main__":
    assert same_table()
    if sys.argv[1] == "check":
        sib.check(int(float(sys.argv[2])) if len(sys.argv) > 2 else 3_000_000)
    elif sys.argv[1] == "far":
        sib.far(int(sys.argv[2]), float(sys.argv[3]))
    else:
        for n, s in sib.sweeps(int(float(sys.argv[2]))):
            print(n, s, *(sib.parse(s + "0") or ["not a counter list"]))
