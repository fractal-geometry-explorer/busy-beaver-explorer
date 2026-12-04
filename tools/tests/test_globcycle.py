"""Tests of bbtools.globcycle: the cubic machine of busycoq's CubicMachines.v (TM41) is caught as a whole-tape
translated cycle and the rule's prediction holds under plain macro steps; a machine on which the first version
mistook a one-cycle Collatz rule for a cycle is not reported.

usage: python3 tools/tests/test_globcycle.py   (about two minutes)
"""
import os
import sys
import time
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "py"))

from bbtools.globcycle import GlobSim, verify_hit  # noqa: E402


class TestGlobCycle(unittest.TestCase):
    def test_cubic(self):
        s = GlobSim("1RB1RA_1RC1LB_1LD0RA_1LA0LE_---0LF_0RC0LB", 1)
        s.grun(3_000_000, deadline=time.time() + 120)
        self.assertIsNotNone(s.nonhalt)
        self.assertIn("global translated cycle", s.nonhalt)
        self.assertTrue(verify_hit(s))

    def test_no_false_hit(self):
        s = GlobSim("1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE", 4, back=1)
        s.grun(5_700_000, deadline=time.time() + 150)
        self.assertIsNone(s.nonhalt)


if __name__ == "__main__":
    unittest.main()
