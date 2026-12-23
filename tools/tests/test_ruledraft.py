"""Tests of tools/ruledraft: evsnap's token output agrees with the cells it reads, the reader finds the known
two-rule table of a simple counter, the law finder recovers an affine law and a residue split, and autoprove's
rules (when Lean is installed) compile, the coverage pass (cover.py) covers every visit of a short run, and a rule
with an inner loop (itersym.py) compiles.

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

    @unittest.skipUnless(shutil.which("lean"), "lean not installed")
    def test_iterated_rule(self):
        """An inner loop: the round lemma, k rounds by induction and the visit rule that uses them, in Lean."""
        import cover
        m = "1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---"
        c = cover.Cover(m)
        it = R.draft(m, 3e5, 10 ** 7, keep=True)["_int"]
        c.evs, c.vocab, c.pairs = it["evs"], list(it["vocab"]), []
        c.toks = [cover.retokenize(t, c.vocab) for t in it["toks"]]
        pair = (730, 731)      # steps 251,824 to 259,845: no visit to either end, 12 rounds of a loop
        self.assertEqual(c.evs[731]["step"] - c.evs[730]["step"], 8021)
        th, rule = c.open_rule(pair, 12, iterate=True)
        self.assertTrue(th, rule)
        self.assertEqual(len(rule["loops"]), 1)
        self.assertTrue(c.matches(rule, pair))
        for part in ("theorem rule_cyc1", "def rule_time1", "theorem rule_iter1", "induction k", "theorem rule "):
            self.assertIn(part, th)
        d = tempfile.mkdtemp()
        repo = os.path.dirname(os.path.dirname(HERE))
        shutil.copy(os.path.join(repo, "holdouts", m, "lean", "Machine.lean"), d)
        txt = cover.symtm.rules_file("Machine", cover.autoprove.machine_ns(m), [th], "test")
        with open(os.path.join(d, "VisitRules.lean"), "w") as f:
            f.write(txt.replace("\nnamespace ", "\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 100000\n\nnamespace ", 1))
        p = subprocess.run([os.path.join(repo, "tools", "lean", "check.sh"), d, "Machine.lean", "VisitRules.lean"],
                           capture_output=True, text=True)
        shutil.rmtree(d, ignore_errors=True)
        self.assertEqual(p.returncode, 0, (p.stdout + p.stderr)[-2000:])

    def test_cover_render(self):
        import cover
        vocab = ["011", "1"]
        spec = [(0, ("v0", 8, 3, "gback")), (1, 7), ("0", 1)]
        self.assertEqual(cover.render(spec, vocab, "L", "C", False), "0^inf C> (011011011)^v0+2 0 1 1 0 1 1 (1)^7 0 R")
        self.assertEqual(cover.render([(1, ("v0", 5, 1, "plain"))], vocab, "R", "A", True), "0^inf (1)^v0+4 A> 1 0^inf")
        self.assertIsNone(cover.render([(1, ("v0", 0, 2, "front"))], vocab, "R", "A", True))
        tk = cover.retokenize([("100" * 9 + "11", 1)], vocab)
        self.assertEqual([(vocab[s] if isinstance(s, int) else s, k) for s, k in tk], [("100", 9), ("11", 1)])

    def test_cover_whole_run(self):
        # every visit of the first 3e7 steps: the two batch rules, the phase changes (among them (011)^n -> 1^(3n+2))
        # and the chains over the left end's visits
        import cover
        res = cover.cover(M, 3e7, budget=600)
        run = res["run"]
        self.assertEqual(run["uncovered"], 0, run["open"])
        self.assertEqual(run["covered"] + run["chains"], run["pairs"])
        self.assertGreater(run["chains"], 5)
        self.assertEqual(res["proved"][0]["how"], "batch")
        self.assertTrue(any(p["how"] == "open" and "(111)^v0" in p["end"] for p in res["proved"]), "tripling rule")
        self.assertTrue(any(p["how"] == "leg" for p in res["proved"]))
        self.assertEqual(sum(run["hits"][p["name"]] for p in res["proved"] if p["how"] != "leg"), run["covered"])


if __name__ == "__main__":
    unittest.main()
