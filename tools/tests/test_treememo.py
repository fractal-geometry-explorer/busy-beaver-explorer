"""tools/c/treememo.cpp (memoized tree of blocks) against direct simulation: the BB5 champion's halting step, and every new leftmost
or rightmost cell of 1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB in the first 10^7 steps (step, state, side and whole tape).

usage: python3 tools/tests/test_treememo.py     (needs g++; a few seconds)
"""
import os
import subprocess
import tempfile
import unittest

C = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "c")
BB5 = "1RB1LC_1RC1RB_1RD0LE_1LA1LD_---0LA_------"
M = "1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB"


def direct(tm, pre, stop):
    """(step, state, side, tape) at each new extreme cell after `pre` steps"""
    t = [[(int(r[i]), 1 if r[i + 1] == "R" else -1, ord(r[i + 2]) - 65) if r[i] != "-" else None for i in (0, 3)] for r in tm.split("_")]
    tape = [0] * 4000
    h = lo = hi = 2000
    s = k = 0
    out = []
    while k < stop:
        w, d, s = t[s][tape[h]]
        tape[h] = w
        h += d
        k += 1
        if h < lo or h > hi:
            side = "L" if h < lo else "R"
            lo, hi = min(lo, h), max(hi, h)
            if k > pre:
                out.append((str(k), "ABCDEF"[s], side, "".join(map(str, tape[lo:hi + 1]))))
    return out


class T(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        d = tempfile.mkdtemp()
        cls.exe = {}
        for b in (2, 4):
            cls.exe[b] = os.path.join(d, "treememo%d" % b)
            subprocess.check_call(["g++", "-O2", "-DB=%d" % b, "-o", cls.exe[b], os.path.join(C, "treememo.cpp")])

    def run_tm(self, b, *args):
        out = subprocess.run([self.exe[b]] + list(args), capture_output=True, text=True, timeout=600).stdout
        return [l.split() for l in out.splitlines()]

    def test_bb5(self):
        # 47,176,870 steps with the halting transition itself, which treememo does not count
        last = self.run_tm(4, BB5, "1000", "1000000", "3e3")[-1]
        self.assertEqual((last[0], last[3]), ("47176869", "HALT"))

    def test_every_new_cell(self):
        want = direct(M, 1000, 10 ** 7)
        self.assertGreater(len(want), 100)
        for b in (2, 4):
            got = [(p[0], p[2], p[3], p[-1].replace(">", "")) for p in self.run_tm(b, M, "1000", str(len(want)), "3e3")]
            self.assertEqual(got, want)


if __name__ == "__main__":
    unittest.main()
