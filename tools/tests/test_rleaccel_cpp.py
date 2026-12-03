"""tools/c/rleaccel.cpp is a port of bbtools.rleaccel with the same policy: after the same number of macro steps
both must report the same machine step count and tape width, and the same halt, without a back symbol, with one
(K with a trailing b) and with a window of 2 or 3 blocks behind the head (K b2, K b3).  The C++ tape is also
compared cell for cell (state and head position too) with a direct run of tools/c/tmrun.c for the same number of
steps, and BB(5) must halt after exactly 47,176,870 steps at every K and window.

usage: python3 tools/tests/test_rleaccel_cpp.py     (needs g++)
"""
import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "py"))

from bbtools.rleaccel import Sim  # noqa: E402

CASES = [
    ("1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA", 1, 300000),
    ("1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB", 2, 300000),
    ("1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA", 1, 200000),
    ("1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE", 3, 200000),
    ("1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA", 2, 200000),
    ("1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA", 2, 3000),
    ("1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA", 4, 5000),
    ("1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---", 6, 15000),
]
# runs that stopped near 10^37 with 64-bit counts; now they stop with OVERFLOW above 10^60, within 15,000 macro steps
DEEP = [
    ("1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC", 6, True),
    ("1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA", 6, True),
    ("1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE", 6, True),
]
# machines that gained the most from the back symbol in the 608-holdout sweep, plus the cases above
DIRECT = [m for m, _, _ in CASES] + [
    "1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA",
    "1RB0RE_1LC0RA_1RF0RD_---1LE_0LB1LE_1LE1RC",
    "1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE",
]
DIRECT_MAX_STEPS = 3 * 10 ** 7


def expand_cpp(line, k):
    """'tape Q D | L runs | R runs' -> (state, cells, head index)"""
    _, q, d, rest = line.split(" ", 3)
    left, right = rest.split("|")[1:3]
    def cells(runs):
        out = []
        for r in runs.split():
            sym, c = r.split(":")
            out.append(format(int(sym), "0%db" % k) * int(c))
        return "".join(out)
    lc = cells(left)
    rc = "".join(reversed([cells(r) for r in right.split()]))
    head = len(lc) if d == "1" else len(lc) - 1
    return int(q), lc + rc, head


def expand_direct(line):
    """tmrun's 'STEPS 1^5 0 C>1 1^2' -> (state, cells, head index)"""
    out, head, q = "", None, None
    for w in line.split()[1:]:
        if ">" in w:
            q = ord(w[0]) - 65
            head = len(out)
            w = w[2:]
        b, _, c = w.partition("^")
        out += b * (int(c) if c else 1)
    return q, out, head


def strip(q, cells, head):
    if head < 0:
        cells, head = "0" * -head + cells, 0
    cells = cells.ljust(head + 1, "0")
    lo = len(cells) - len(cells.lstrip("0"))
    lo = min(lo, head)
    t = cells[lo:]
    hi = len(t.rstrip("0"))
    return q, t[:max(hi, head - lo + 1)], head - lo

BB5 = "1RB1LC_1RC1RB_1RD0LE_1LA1LD_---0LA"


class T(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.dir = tempfile.mkdtemp()
        cls.exe = os.path.join(cls.dir, "rleaccel")
        cdir = os.path.join(os.path.dirname(HERE), "c")
        subprocess.check_call(["g++", "-O2", "-w", "-o", cls.exe, os.path.join(cdir, "rleaccel.cpp")])
        cls.tmrun = os.path.join(cls.dir, "tmrun")
        subprocess.check_call(["gcc", "-O2", "-w", "-o", cls.tmrun, os.path.join(cdir, "tmrun.c")])

    def run_cpp(self, m, k, n, *extra):
        return subprocess.check_output([self.exe, m, str(k), str(n), *extra], text=True).strip().split("\n")

    def test_same_as_python(self):
        for m, k, n in CASES:
            for back in (0, 1, 2, 3):
                s = Sim(m, k, back=back)
                out = self.run_cpp(m, "%d%s" % (k, ["", "b", "b2", "b3"][back]), n)
                w = out[-2].split()
                # the C++ program stops at OVERFLOW (128-bit run lengths, 256-bit steps); compare where it stopped
                s.run(int(w[1]))
                self.assertEqual((int(w[1]), int(w[3]), int(w[5])), (s.nmacro, s.steps, s.width()), (m, k, back))
                if out[-1].startswith("OVERFLOW"):
                    # the C++ run stops on the exact state of its last macro step: either that step or the next one
                    # (a jump the C++ program did not make) passes its limits
                    s.run(s.nmacro + 1)
                    self.assertTrue(s.steps > 2 ** 250 or max(c for _, c in s.L + s.R) > 2 ** 100, (m, k, back))
                else:
                    self.assertEqual(out[-1], "no halt in the first %d steps" % s.steps, (m, k, back))

    def test_past_old_ceiling(self):
        """runs that the 64-bit version stopped near 10^37 now go on to about 10^61, step for step as rleaccel.Sim;
        the last macro step before OVERFLOW agrees too, and the next one passes 2^100 or 2^250 in Python"""
        for m, k, back in DEEP:
            out = self.run_cpp(m, "%d%s" % (k, "b" if back else ""), 10 ** 6)
            self.assertTrue(out[-1].startswith("OVERFLOW"), (m, out[-1]))
            w = out[-2].split()
            self.assertGreater(int(w[3]), 10 ** 60, m)
            s = Sim(m, k, back=back)
            s.run(int(w[1]))
            self.assertEqual((int(w[1]), int(w[3]), int(w[5])), (s.nmacro, s.steps, s.width()), m)
            s.run(s.nmacro + 1)
            self.assertTrue(s.steps > 2 ** 250 or max(c for _, c in s.L + s.R) > 2 ** 100, m)

    def test_against_direct(self):
        n = jumps = 0
        for m in DIRECT:
            for k in range(1, 7):
                for b in ("", "b", "b2", "b3"):
                    if len(b) > 1 and k * (int(b[1]) + 1) > 18:
                        continue
                    for macro in (3000, 30000, 300000):
                        out = self.run_cpp(m, "%d%s" % (k, b), macro, "--tape")
                        w = out[-3].split()
                        steps = int(w[3])
                        if steps > DIRECT_MAX_STEPS:
                            break
                        self.assertTrue(out[-1].startswith("no halt"), (m, k, b, out[-1]))
                        d = subprocess.check_output([self.tmrun, m, str(steps), "every", str(steps)],
                                                    text=True).strip().split("\n")
                        self.assertEqual(d[-1].split()[:2], ["running", str(steps)], (m, k, b))
                        self.assertEqual(strip(*expand_cpp(out[-2], k)), strip(*expand_direct(d[-2])),
                                         (m, k, b, macro))
                        n += 1
                        jumps += int(w[-1])
        self.assertGreater(n, 300)
        self.assertGreater(jumps, 1000)

    def test_bb5_halts(self):
        for k in range(1, 7):
            for b in ("", "b", "b2", "b3"):
                self.assertEqual(self.run_cpp(BB5, "%d%s" % (k, b), 10 ** 8)[-1], "HALTED after 47176870 steps",
                                 (k, b))

    def test_auto(self):
        for a in ("auto", "auto2"):
            out = self.run_cpp(BB5, a, 10 ** 8, "--probe", "0.5")
            self.assertTrue(out[0].startswith("probe:"))
            self.assertEqual(out[-1], "HALTED after 47176870 steps")


if __name__ == "__main__":
    unittest.main()
