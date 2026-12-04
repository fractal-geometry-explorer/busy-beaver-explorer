"""Tests of c/levgram.c and bbtools.levgram: the macro machine is exact (BB(5) halts at 47,176,870 steps at every
block size), a binary ruler sequence compresses to one rule per level with lengths doubling, and the carry screen
passes a draining ternary odometer (positive control) but not a machine whose ends never carry.

usage: python3 tools/tests/test_levgram.py   (under a minute)
"""
import os
import subprocess
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "py"))

from bbtools import levgram as L  # noqa: E402

BB5 = "1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA"


class TestLevgram(unittest.TestCase):
    def test_exact_halt(self):
        for k in range(1, 7):
            out = subprocess.run([L.build(), BB5, str(k), "100000000", "m"], capture_output=True, text=True,
                                 check=True).stdout
            g = L.parse(out)
            self.assertEqual(g["stop"], "halt", k)
            self.assertEqual(int(g["steps"]), 47176870, k)

    def test_ruler(self):
        def v(i):
            k = 0
            while i % 2 == 0:
                i //= 2
                k += 1
            return k
        s = L.summarize(L.run("-", 1, 10 ** 6, "m", [v(i) for i in range(1, 2 ** 16)]))
        self.assertLess(s["size"], 60)
        lens = sorted(lv["len"] for lv in s["chain"])
        self.assertGreaterEqual(len(lens), 12)
        self.assertGreaterEqual(lens[-1], 2 ** 14 - 1)
        for a, b in zip(lens, lens[1:]):
            self.assertLessEqual(b, 2 * a + 2)        # one level per doubling, none skipped

    def test_odometer_passes(self):
        r = L.analyse("1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD", 4, (1e6, 1e7, 4e7), "c")
        self.assertTrue(L.passes(r))

    def test_bouncer_fails(self):
        # Antihydra-like cryptid: its ends change by at most a few items, every arrival, without carries
        r = L.analyse("1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA", "auto", (1e6, 1e7), "c")
        self.assertFalse(L.passes(r))


if __name__ == "__main__":
    unittest.main()
