"""Checks the step cost of a pass (py/stepcount.py, c/stepcount.c) against the machine.

usage: python3 bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/tests/test_stepcount.py
"""
import os
import random
import re
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "py"))

import passmap  # noqa: E402
import stepcount  # noqa: E402


class StepCount(unittest.TestCase):
    def test_random_lists(self):
        rnd, seen = random.Random(11), 0
        for _ in range(3000):
            y = [rnd.randint(1, 60) for _ in range(rnd.randint(1, 8))]
            c = stepcount.cost(y)
            if c is None:
                continue
            seen += 1
            self.assertEqual(passmap.run_pass(y)[1], c, y)
        self.assertGreater(seen, 1000)

    def test_blank_run(self):
        y, t = list(passmap.FIRST), 17
        for n in range(150):
            r = passmap.run_pass(y)
            y, t = r[0], t + r[1]
        self.assertEqual(t, stepcount.steps_at(150))

    def test_c(self):
        with tempfile.TemporaryDirectory() as d:
            exe = os.path.join(d, "stepcount")
            subprocess.run(["gcc", "-O2", "-o", exe, os.path.join(ROOT, "c", "stepcount.c")], check=True)
            out = subprocess.run([exe, "20000"], capture_output=True, text=True, check=True).stdout
        got = {int(a): int(b) for a, b in re.findall(r"^pass (\d+) ones \d+ steps (\d+)$", out, re.M)}
        self.assertEqual(sorted(got), [1, 10, 100, 1000, 10000, 20000])
        for n, t in got.items():
            self.assertEqual(t, stepcount.steps_at(n))


if __name__ == "__main__":
    unittest.main()
