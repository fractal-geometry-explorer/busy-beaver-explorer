"""Tests of bbtools.tcrec (the record test for translated cyclers inside the accelerated simulator) and of the same
test in tools/c/rleaccel.cpp (--tc).

Every translated-cycle verdict found on random 4-state machines must survive a direct run five periods past it,
halting machines (BB(4), BB(5) champions, random halters) must get no such verdict, and the C++ verdicts must agree
with the Python ones.

usage: python3 tools/tests/test_tcrec.py
"""
import os
import random
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "py"))

from bbtools.rleaccel import parse  # noqa: E402
from bbtools.tcrec import TCSim  # noqa: E402

BB4 = "1RB1LB_1LA0LC_---1LD_1RD0RA"
BB5 = "1RB1LC_1RC1RB_1RD0LE_1LA1LD_---0LA"


def direct_halt(m, n):
    T = parse(m)
    tape, p, q = {}, 0, 0
    for i in range(n):
        t = T[(q, tape.get(p, 0))]
        if t is None:
            return i + 1
        tape[p] = t[0]
        p += t[1]
        q = t[2]
    return None


def rand_machines(seed, n, ns=4):
    r = random.Random(seed)
    out = []
    for _ in range(n):
        rows = []
        for q in range(ns):
            row = ""
            for b in range(2):
                row += "---" if (q == ns - 1 and b == 1) else r.choice("01") + r.choice("LR") + chr(65 + r.randrange(ns))
            rows.append(row)
        out.append("_".join(rows))
    return out


_CPP = None


def cpp():
    global _CPP
    if _CPP is None:
        exe = os.path.join(tempfile.mkdtemp(), "rleaccel")
        subprocess.run(["g++", "-O2", "-o", exe, os.path.join(ROOT, "tools", "c", "rleaccel.cpp")], check=True)
        _CPP = exe
    return _CPP


class TestTC(unittest.TestCase):
    def test_random_verdicts_hold(self):
        pos = 0
        for m in rand_machines(7, 250):
            for k, w in ((1, 0), (2, 0), (3, 1)):
                s = TCSim(m, k, back=w)
                s.run(3000)
                if s.tc:
                    pos += 1
                    _, _, _, _, s1, s2, _, _ = s.tc
                    self.assertIsNone(direct_halt(m, s2 + 5 * (s2 - s1) + 1000), m)
                    break
                if s.halted:
                    self.assertIsNotNone(direct_halt(m, 10 ** 6), m)
        self.assertGreater(pos, 30)

    def test_halters(self):
        for m, k in ((BB4, 1), (BB4, 2), (BB5, 2), (BB5, 3)):
            s = TCSim(m, k)
            s.run(10 ** 6)
            self.assertIsNone(s.tc, m)
            self.assertTrue(s.halted, m)

    def test_cpp_agrees(self):
        exe = cpp()
        for m in rand_machines(9, 120):
            s = TCSim(m, 2)
            s.run(3000)
            o = subprocess.run([exe, m, "2", "3000", "--tc"], capture_output=True, text=True).stdout
            self.assertEqual(s.tc is not None, "translated cycle" in o, m)
        o = subprocess.run([exe, BB5, "3", "1000000", "--tc"], capture_output=True, text=True).stdout
        self.assertIn("HALTED", o)


if __name__ == "__main__":
    unittest.main()
