"""Tests of tools/ruledraft: evsnap's token output agrees with the cells it reads, the reader finds the known
two-rule table of a simple counter, the law finder recovers an affine law and a residue split, and autoprove's
rules (when Lean is installed) compile.

usage: python3 tools/tests/test_ruledraft.py   (about a minute; the Lean part is skipped without lean)
"""
import os
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
RD = os.path.join(os.path.dirname(HERE), "ruledraft")
sys.path.insert(0, RD)

import ruledraft as R  # noqa: E402

# R15 holdout whose last phase at 1e9 steps is the two alternating visit rules  B> 1 a^x b^y -> C> a^(x+1) b^(y-2)
# and back (a = 011, b = 1)
M = "1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---"


def expand(tok_line, vocab):
    out = []
    for t in tok_line.split():
        if "^" in t:
            w, k = t.split("^")
            out.append(vocab[ord(w) - ord("a")] * int(k))
        else:
            out.append(t)
    return "".join(out)


class TestRuledraft(unittest.TestCase):
    def test_tokens_match_cells(self):
        R.build()
        raw, _, _ = R.evsnap(M, 3e7, 200, 240, 4)
        vocab = ["011", "1"]
        tok, _, _ = R.evsnap(M, 3e7, 200, 240, 4, words=vocab)
        self.assertEqual(len(raw), len(tok))
        for a, b in zip(raw, tok):
            self.assertEqual(a["step"], b["step"])
            self.assertEqual(expand(b["cells"], vocab), a["cells"])

    def test_two_rule_table(self):
        r = R.draft(M, 1e9, 20000)
        self.assertEqual(r["verdict"], "drafted")
        self.assertEqual(sorted(x["states"] for x in r["rules"][:2]), ["B→C", "C→B"])
        laws = " ".join(" ".join(x["laws"]) for x in r["rules"][:2])
        self.assertIn("+ 1", laws)
        self.assertIn("− 2", laws)

    def test_laws(self):
        olds = {"x": list(range(10, 40))}
        self.assertEqual(R.law_for(olds, ["x"], [3 * x + 1 for x in olds["x"]])[0], "3·x + 1")
        col = [3 * x // 2 if x % 2 == 0 else (3 * x + 1) // 2 for x in olds["x"]]
        lw = R.law_for(olds, ["x"], col)
        self.assertTrue(lw and lw[0].startswith("by x mod 2"), lw)
        self.assertIsNone(R.law_for(olds, ["x"], [x * x for x in olds["x"]]))

    @unittest.skipUnless(shutil.which("lean"), "lean not installed")
    def test_autoprove_lean(self):
        import autoprove
        res = autoprove.autoprove(M, 1e9, 20000, max_rules=2)
        self.assertGreaterEqual(res["cover"], 0.99)
        d = tempfile.mkdtemp()
        repo = os.path.dirname(os.path.dirname(HERE))
        shutil.copy(os.path.join(repo, "holdouts", M, "lean", "Machine.lean"), d)
        txt = autoprove.symtm.rules_file("Machine", autoprove.machine_ns(M), [p["lean"] for p in res["proved"]], "test")
        with open(os.path.join(d, "VisitRules.lean"), "w") as f:
            f.write(txt)
        p = subprocess.run([os.path.join(repo, "tools", "lean", "check.sh"), d, "Machine.lean", "VisitRules.lean"],
                           capture_output=True, text=True)
        self.assertEqual(p.returncode, 0, p.stdout[-2000:] + p.stderr[-2000:])


if __name__ == "__main__":
    unittest.main()
