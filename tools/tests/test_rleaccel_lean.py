"""Tests of bbtools.rleaccel_lean: the Lean proofs written for the rules of rleaccel_rec.py must compile.

Short runs: 1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA on the back-symbol macro machine (level-1 rules, blank tape
read and written at both window edges) and 1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA--- at K = 2 (level-2 rules, whose
proofs use earlier rules' `_iter` theorems), and 1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA at K = 3 carrying two blocks
behind the head (a wider back window); and two runs with affine (multiplying) rules.  Also checks that recording does
not change the run.

usage: python3 tools/tests/test_rleaccel_lean.py
"""
import os
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
TOOLS = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(TOOLS, "py"))

from bbtools import leangen  # noqa: E402
from bbtools.rleaccel_rec import RecSim  # noqa: E402
from bbtools.rleaccel_lean import Writer  # noqa: E402

CASES = [("1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA", 2, True, 3000),
         ("1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---", 2, False, 400),
         ("1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA", 3, 2, 600),
         # affine rules: x -> 4x + 15 (no counter, so it repeats forever), and with "all" a rule with a counter,
         # a sum of two lengths and a length reset to a constant
         ("1RB1LA_0RE1RF_---1RF_1LF0RE_1LE0LA_1LD0RE", 2, True, 2000, "exp"),
         ("1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---", 2, True, 1500, "all")]


def lean_env():
    lean = os.environ.get("LEAN") or shutil.which("lean")
    lib = os.environ.get("LEANLIB") or os.path.join(os.path.dirname(os.path.dirname(os.path.realpath(lean))),
                                                    "lib", "lean")
    return lean, lib


class TestRecord(unittest.TestCase):
    def test_same_run(self):
        for m, k, back, n, *aff in CASES:
            # a recorded run proves no Collatz rules
            a = RecSim(m, k, back=back, affine=(aff or ["exp"])[0], collatz=False)
            b = RecSim(m, k, back=back, record=True, affine=(aff or ["exp"])[0])
            a.run(n)
            b.run(n)
            self.assertEqual((a.steps, a.q, a.d, a.L, a.R), (b.steps, b.q, b.d, b.L, b.R))
            self.assertEqual(len(b.proofs), b.nrules)


class TestLean(unittest.TestCase):
    @unittest.skipUnless(shutil.which("lean") or os.environ.get("LEAN"), "no Lean installed")
    def test_compiles(self):
        lean, lib = lean_env()
        subprocess.run([os.path.join(TOOLS, "lean", "check.sh")], check=True, capture_output=True,
                       env=dict(os.environ, LEAN=lean, LEANLIB=lib))
        for m, k, back, n, *aff in CASES:
            s = RecSim(m, k, back=back, record=True, affine=(aff or ["exp"])[0])
            s.run(n)
            w = Writer(s)
            txt = w.file("Mach", "Mach", "test rules")
            self.assertEqual(w.failed, {})
            if aff:
                self.assertIn("_pow k", txt)          # an affine rule's k cycles
            if not back:
                self.assertTrue(any(p[0][6] >= 2 for p in s.proofs), "no level-2 rule in the test run")
                self.assertIn("obtain ⟨t", txt)      # a cycle proof that applies an earlier rule
            d = tempfile.mkdtemp()
            with open(os.path.join(d, "Mach.lean"), "w") as f:
                f.write(leangen.machine_lean(m, "Mach"))
            with open(os.path.join(d, "Rules.lean"), "w") as f:
                f.write(txt)
            env = dict(os.environ, LEAN_PATH=f"{lib}:{os.path.join(TOOLS, 'lean', 'out')}:{d}")
            subprocess.run([lean, "Mach.lean", "-o", "Mach.olean"], cwd=d, check=True, env=env, capture_output=True)
            r = subprocess.run([lean, "Rules.lean"], cwd=d, env=env, capture_output=True, text=True)
            self.assertEqual(r.returncode, 0, (r.stdout + r.stderr)[:5000])


if __name__ == "__main__":
    unittest.main()
