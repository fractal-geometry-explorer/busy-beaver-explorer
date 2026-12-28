"""tools/c/rightmemo.cpp (remembered trips through whole right parts of the tape): the BB5 champion's halting step, as it is and with left
and right exchanged, and a machine whose trips are long: far more steps than moves.

usage: python3 tools/tests/test_rightmemo.py     (needs g++; a few seconds, 700 MB)
"""
import os
import subprocess
import tempfile
import unittest

C = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "c")
BB5 = "1RB1LC_1RC1RB_1RD0LE_1LA1LD_---0LA_------"
LONG = "1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE"


class T(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.exe = os.path.join(tempfile.mkdtemp(), "rightmemo")
        subprocess.check_call(["g++", "-O2", "-o", cls.exe, os.path.join(C, "rightmemo.cpp")])

    def run_tm(self, *args):
        return subprocess.run([self.exe] + list(args), capture_output=True, text=True, timeout=600).stdout.split()

    def test_bb5(self):
        # 47,176,870 steps with the halting transition itself, which is not counted here
        self.assertEqual(self.run_tm(BB5, "60")[-2:], ["HALT", "47176869"])
        self.assertEqual(self.run_tm(BB5, "60", "mirror")[-2:], ["HALT", "47176869"])

    def test_long_trips(self):
        out = self.run_tm(LONG, "2", "mirror")
        self.assertGreater(int(out[out.index("steps") + 1]), 100 * int(out[out.index("moves") + 1]))


if __name__ == "__main__":
    unittest.main()
