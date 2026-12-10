"""Tests of bbtools.sweeplist: at every sampled macro step the accelerated run (list nodes, unit rules, round
jumps) must agree with a direct cell-by-cell run (tools/c/tapesteps.c, built with gcc): same step count, state, head
position and cells.  Also the BB(5) champion's halt and step count.

usage: python3 tools/tests/test_sweeplist.py   (about 1 minute)
"""
import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "py"))

from bbtools.sweeplist import SweepSim  # noqa: E402
from bbtools.sweeplist_check import check  # noqa: E402

CASES = [
    # (machine, K, back, macro steps): list-of-pairs and list-of-counters machines from G10, plus others
    ("1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---", 2, 1, 200000),
    ("1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---", 3, 0, 200000),
    ("1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC", 2, 1, 200000),
    ("1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB", 2, 0, 200000),
    ("1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0RD---", 2, 1, 200000),
    ("1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE", 4, 1, 100000),
]
BB5 = "1RB1LC_1RC1RB_1RD0LE_1LA1LD_---0LA"


class TestSweepList(unittest.TestCase):
    def test_against_direct(self):
        for m, k, back, macro in CASES:
            with self.subTest(m=m, k=k, back=back):
                n, bad, s = check(m, k, macro, 25, back=back)
                self.assertGreater(n, 5)
                self.assertEqual(bad, 0)

    def test_bb5(self):
        for k, back in ((1, 0), (2, 0), (3, 1)):
            s = SweepSim(BB5, k, back=back)
            s.run(max_macro=10 ** 8)
            self.assertIsNotNone(s.halted)
            self.assertEqual(s.steps, 47176870)


if __name__ == "__main__":
    unittest.main()
