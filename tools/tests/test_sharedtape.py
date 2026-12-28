"""tools/c/sharedtape.cpp (shared trees, remembered crossings): the halting step of the BB5 champion, for several block lengths and
with tables so small that they are emptied often.

usage: python3 tools/tests/test_sharedtape.py     (needs g++; a few seconds)
"""
import os
import subprocess
import tempfile
import unittest

C = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "c")
BB5 = "1RB1LC_1RC1RB_1RD0LE_1LA1LD_---0LA_------"


class SharedTape(unittest.TestCase):
    def test_halts(self):
        with tempfile.TemporaryDirectory() as d:
            exe = os.path.join(d, "sharedtape")
            subprocess.run(["g++", "-O2", "-o", exe, os.path.join(C, "sharedtape.cpp")], check=True)
            for k, lg in ((16, 18), (11, 12), (6, 11), (1, 12)):
                out = subprocess.run([exe, BB5, "60", str(k), str(lg)], capture_output=True, text=True, check=True).stdout
                self.assertIn("halts after 47176870 steps", out, (k, lg))


if __name__ == "__main__":
    unittest.main()
