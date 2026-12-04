"""Tests of bbtools.rleaccel_halt: a halt found by rleaccel_rec becomes a Lean theorem `halts : HaltsFromBlank`.

* the Python twin of the Lean run (`mirror_run`) reaches the halt of small champions, with and without rules, and
  with a carried block;
* with Lean installed: the BB(5) champion at K = 3 (5 rules, 12 jumps) and the BB(4) champion compile, the run
  evaluated by the kernel (`decide +kernel`, no `native_decide` axiom), and `halts` uses only the standard axioms.

usage: python3 tools/tests/test_rleaccel_halt.py
"""
import os
import shutil
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
TOOLS = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(TOOLS, "py"))

from bbtools import rleaccel_halt as rh  # noqa: E402

BB5 = "1RB1LC_1RC1RB_1RD0LE_1LA1LD_---0LA"
BB4 = "1RB1LB_1LA0LC_---1LD_1RD0RA"


class TestMirror(unittest.TestCase):
    def test_halts(self):
        for m, ka, n in ((BB5, "3", 2000), (BB4, "1", 200), (BB4, "2b", 200), (BB5, "2b", 60000)):
            d = tempfile.mkdtemp()
            out = rh.certify(m, ka, n, d, log=lambda *_: None, plain=0)
            self.assertGreater(out["moves"], 0)
            if ka == "3":
                self.assertGreater(out["kinds"]["jump"], 0)
            shutil.rmtree(d)

    def test_plain_first(self):
        # the BB(5) champion halts within 2*10^6 plain moves at K = 3: no rule is used
        d = tempfile.mkdtemp()
        out = rh.certify(BB5, "3", 2000, d, log=lambda *_: None)
        self.assertEqual(out["kinds"]["jump"], 0)
        self.assertEqual(out["used"], 0)
        shutil.rmtree(d)

    def test_no_halt(self):
        with self.assertRaises(rh.CertFail):
            rh.certify(BB5, "3", 50, tempfile.mkdtemp(), log=lambda *_: None)


class TestLean(unittest.TestCase):
    @unittest.skipUnless(shutil.which("lean") or os.environ.get("LEAN"), "no Lean installed")
    def test_compiles(self):
        import subprocess
        lean = os.environ.get("LEAN") or shutil.which("lean")
        lib = os.environ.get("LEANLIB") or os.path.join(os.path.dirname(os.path.dirname(os.path.realpath(lean))),
                                                        "lib", "lean")
        subprocess.run([os.path.join(TOOLS, "lean", "check.sh")], check=True, capture_output=True,
                       env=dict(os.environ, LEAN=lean, LEANLIB=lib))
        for m, ka, n in ((BB5, "3", 2000), (BB4, "2b", 200)):
            d = tempfile.mkdtemp()
            rh.certify(m, ka, n, d, kernel=True, log=lambda *_: None, plain=0)
            ok, out = rh.check(d, lean, lib)
            self.assertTrue(ok, out[-3000:])
            ax = [ln for ln in out.splitlines() if "depends on axioms" in ln]
            self.assertEqual(len(ax), 1, out)
            self.assertNotIn("native", ax[0])
            self.assertNotIn("sorry", ax[0])
            shutil.rmtree(d)


if __name__ == "__main__":
    unittest.main()
