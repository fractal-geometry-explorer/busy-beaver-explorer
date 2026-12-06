"""Tests of bbtools.lean2coq: the Lean shift rules of a few holdouts become busycoq lemmas.

Always: the rules of three holdouts are read and translated (plain runs and crossings; re-bracketings; a mirrored
table, a `.symm` re-bracketing and a halting configuration), and a rule with an unknown proof shape is reported, not
guessed.  With `coqc` on the path and BUSYCOQ set to a built busycoq `verify/` directory (Individual62.vo), the
output is also compiled.

usage: [BUSYCOQ=/path/to/busycoq/verify] python3 tools/tests/test_lean2coq.py
"""
import os
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
TOOLS = os.path.dirname(HERE)
ROOT = os.path.dirname(TOOLS)
sys.path.insert(0, os.path.join(TOOLS, "py"))
from bbtools import lean2coq  # noqa: E402

CASES = {
    # mirrored sweep rules: runs and crossings only
    "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RE---": (["Rules.lean"], 13),
    # re-bracketings (`simp only [steps_zero, show _ = _ from rep_rotate ..]`)
    "1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA": (["Rules.lean"], None),
    # `.symm` re-bracketings in DMRules.lean
    "1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB": (["DMRules.lean"], None),
}

COQ = shutil.which("coqc") and os.environ.get("BUSYCOQ")


class T(unittest.TestCase):
    def test_holdouts(self):
        for m, (files, n) in CASES.items():
            with self.subTest(m=m), tempfile.TemporaryDirectory() as out:
                r = lean2coq.translate_dir(os.path.join(ROOT, "holdouts", m), out, files=files)
                tr = sum(len(d["translated"]) for d in r["files"].values())
                self.assertGreater(tr, 0)
                if n is not None:
                    self.assertEqual(tr, n)
                self.assertTrue(os.path.exists(os.path.join(out, "report.json")))
                if COQ:
                    p = subprocess.run(["make", "-C", out, f"BUSYCOQ={os.environ['BUSYCOQ']}"],
                                       capture_output=True, text=True)
                    self.assertEqual(p.returncode, 0, p.stdout[-2000:] + p.stderr[-2000:])

    def test_machine_from_table(self):
        lean = os.path.join(ROOT, "holdouts", "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RE---", "lean")
        self.assertEqual(lean2coq.machine_text(lean)[0], "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RE---")

    def test_counts_constant_first(self):
        names = lean2coq.Names()
        nat = lambda s: lean2coq.nat_c(("nexp", lean2coq.tokenize(s)), names)
        self.assertEqual(nat("n + 1"), "1 + n")
        self.assertEqual(nat("(n + 1) * 4"), "4 + 4 * n")
        self.assertEqual(nat("10 * n + 45"), "45 + 10 * n")
        self.assertEqual(nat("a + b + 2"), "2 + (a + b)")
        self.assertEqual(nat("a % 2"), "a mod 2")

    def test_halting_and_unknown(self):
        halt = ("(R : Tape) : step ⟨blank, cons true R, .F⟩ = none", "exact rfl")
        txt, _ = lean2coq.translate("stop", None, halt[0], halt[1], {})
        self.assertIn("halted tm ((blank) {{F}}> (S1 >> v_R))", txt)
        with self.assertRaises(lean2coq.Unsupported):
            lean2coq.translate("x", None, "(n : Nat) : steps (n) ⟨blank, blank, .A⟩ = some ⟨blank, blank, .A⟩",
                               "\n  induction n with\n  | zero => rfl\n  | succ n ih => simp", {})


if __name__ == "__main__":
    unittest.main()
