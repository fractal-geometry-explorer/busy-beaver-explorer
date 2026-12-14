"""Checks on this machine's generated files and its run from blank tape (CI runs them, .github/workflows/tests.yml).

usage: python3 bb6-1RB1RA_1LC1LD/tests/test_machine.py
"""
import json
import os
import random
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
REPO = os.path.dirname(ROOT)
TOOLS = os.path.join(REPO, "tools")
sys.path.insert(0, os.path.join(TOOLS, "py"))
sys.path.insert(0, os.path.join(TOOLS, "pages"))
sys.path.insert(0, os.path.join(ROOT, "py"))

import blank  # noqa: E402
import blocks  # noqa: E402
import macro  # noqa: E402
import tokens  # noqa: E402
import twoblock  # noqa: E402
import symtrace  # noqa: E402
import build_status  # noqa: E402
from bbtools import ctl  # noqa: E402
from bbtools.invariants import conserved  # noqa: E402
from bbtools.leangen import machine_lean  # noqa: E402
from bbtools.machine import Machine, Run, Tape, records  # noqa: E402

M = "1RB1RA_1LC1LD_1LD0LB_1RE0RF_---1RD_1RA1RB"



def page_spec(spec):
    """The spec as holdouts/build_pages.py builds this machine's pages from it: with the standing line and the
    "elsewhere" box (outside proofs) that every holdout page has."""
    sys.path.insert(0, os.path.join(os.path.dirname(TOOLS), "holdouts"))
    import build_pages
    return build_pages.page_spec(spec)

class TestGenerated(unittest.TestCase):
    def test_machine_lean_current(self):
        with open(os.path.join(ROOT, "lean", "Machine.lean")) as f:
            src = f.read()
        doc = "The six-state machine this folder studies; whether it halts from blank tape is open."
        self.assertEqual(src, machine_lean(M, "BB6c", doc))

    def test_rules_lean_current(self):
        out = subprocess.run([sys.executable, os.path.join(ROOT, "lean", "rules.py")], check=True,
                             capture_output=True, text=True).stdout
        with open(os.path.join(ROOT, "lean", "Rules.lean")) as f:
            self.assertEqual(f.read(), out)

    def test_page_current(self):
        with open(os.path.join(ROOT, "status.json")) as f:
            spec = json.load(f)
        spec.setdefault("source", "bb6-1RB1RA_1LC1LD/status.json")
        with open(os.path.join(REPO, "pages", "1RB1RA_1LC1LD", "proof-status.html")) as f:
            self.assertEqual(f.read(), build_status.build(page_spec(spec), spec.get("home", "../index.html")))


    def test_edge_cert_current(self):
        with open(os.path.join(ROOT, "lean", "EdgeCert.lean")) as f:
            self.assertEqual(f.read(), ctl.lean_file(M, 3, "BB6c"))


class TestEdge(unittest.TestCase):
    """The closed tape language of lean/EdgeCert.lean and what lean/Edge.lean draws from it."""

    @classmethod
    def setUpClass(cls):
        cls.AL, cls.AR, cls.S = ctl.search(M, 3)

    def test_closed(self):
        self.assertTrue(ctl.check(M, self.AL, self.AR, self.S))
        self.assertTrue(ctl.no_double_zero(self.AR, self.S))
        B = set(self.AR.blank_only())
        halts = ctl.halting(M, self.AR, self.S)
        self.assertTrue(halts)
        for (s, ql, qr, x, qr2) in halts:
            self.assertEqual((s, x, ctl.show(self.AL.windows[ql])), (4, 0, "111"))
            self.assertIn(qr2, B)

    def test_covers_run(self):
        """Every configuration of the first 20,000 steps is in the set."""
        r = Run(blank.MACHINE)
        while r.steps < 20000:
            t, h = r.tape, r.head
            left = [t.get(p) for p in range(h - 1, t.lo - 1, -1)]
            right = [t.get(p) for p in range(h, t.hi + 1)]
            self.assertIn(ctl.abstract(self.AL, self.AR, r.state, left, right), self.S, r.steps)
            r.step()

    def test_right_no_double_zero(self):
        """`right_no_double_zero` on the run: past the head cell, no 0 0 before the blank region (sampled)."""
        r = Run(blank.MACHINE)
        while r.steps < 10 ** 6:
            for _ in range(997):
                r.step()
            right = "".join(str(r.tape.get(p)) for p in range(r.head + 1, r.tape.hi + 2)).rstrip("0")
            self.assertNotIn("00", right, r.steps)


class TestRun(unittest.TestCase):
    def test_machine(self):
        self.assertEqual(blank.MACHINE.halting_transitions(), ["E0"])

    def test_no_halt_early(self):
        self.assertEqual(blank.summary(10 ** 6), (False, 10 ** 6, 273, 288))

    def test_step_46(self):
        """The configuration of `blank_at_46` in lean/Blank.lean."""
        r = Run(blank.MACHINE)
        r.run(46)
        self.assertEqual(r.config_str(), "1^2 0 1^5 A>0")

    def test_first_left_d(self):
        """The first times D reads the leftmost visited cell (notes/LAB_NOTES.md)."""
        seen = [(r.steps, r.config_str()) for r in blank.d_left(100)]
        self.assertEqual(seen, [(5, "D>0 1^2 0 1"), (29, "D>1 1^2 0 1^3"), (38, "D>0 1^2 0 1^4"),
                                (72, "D>1 1^2 0 1^3 0 1^2"), (81, "D>0 1^2 0 1^4 0 1^2")])

    def test_halt_shape(self):
        """`halt_shape`: D>0 0 halts on its second step, with the halting transition counted (bbchallenge)."""
        tp = Tape()
        tp.set(-1, 1)
        tp.set(2, 1)
        r = Run(blank.MACHINE, state=3, tape=tp, head=0)
        self.assertTrue(r.run(10))
        self.assertEqual(r.steps, 2)

    def test_no_small_invariant(self):
        """No conserved a*ones + b*pos + W[state] modulo 2 to 8 (tools/py/bbtools/invariants.py)."""
        for mod in range(2, 9):
            self.assertEqual(conserved(blank.MACHINE, mod), [], mod)

    def test_c_agrees(self):
        """tools/c/tmrun gives the same records as the Python simulator."""
        out = os.path.join(tempfile.mkdtemp(), "tmrun")
        subprocess.run(["gcc", "-O2", "-o", out, os.path.join(TOOLS, "c", "tmrun.c")], check=True)
        got = subprocess.run([out, M, "100000", "records", "80"],
                             check=True, capture_output=True, text=True).stdout.splitlines()
        py = [f"{t} {side} {r.tape.hi - r.tape.lo} {r.config_str()}" for t, side, r in records(Machine.parse(M), 100000)]
        self.assertEqual(got[:-1], py[:80])
        self.assertEqual(got[-1], "running 100000 " + str(blank.summary(100000)[2]))



def lean_next(ls, n):
    """`next` of lean/Macro.lean, transcribed: `ls` the blocks left of the last, nearest first; `n + 1` the last."""
    x = ls[0] if ls else 0
    tl = ls[1:]
    d = tl[0] if tl else 0
    if n == 3:
        return [x + 6] + tl, 0
    if n % 6 == 3:
        return [x + 2 * ((n - 9) // 6) + 8] + tl, 4 * ((n - 9) // 6) + 4
    if n % 6 == 0 and n > 0:
        return [x + 2 * ((n - 6) // 6) + 6] + tl, 4 * ((n - 6) // 6) + 2
    if n % 6 == 1:
        return [d + 2 * (n // 6) + 2] + tl[1:], x + 4 * (n // 6) + 2
    if n % 6 == 4:
        return [d + 2 * (n // 6) + 4] + tl[1:], x + 4 * (n // 6) + 4
    return None


def one_pass(blocks, limit=10 ** 7):
    """Run from `blocks A>0` (blank around) to the next time A reads the blank cell right of the tape."""
    tp = Tape()
    pos = 0
    for i, b in enumerate(blocks):
        for _ in range(b):
            tp.set(pos, 1)
            pos += 1
        if i < len(blocks) - 1:
            pos += 1
    tp.lo, tp.hi = 0, pos
    r = Run(macro.MACHINE, state=0, tape=tp, head=pos)
    while r.steps < limit:
        if not r.step():
            return macro.HALT
        if r.state == 0 and r.head == r.tape.hi and r.tape.get(r.head) == 0:
            return macro.blocks_of(r.tape.word(r.tape.lo, r.head - 1))
    raise RuntimeError("no pass end")


class TestMacro(unittest.TestCase):
    def test_python_is_lean_next(self):
        """macro.next_pass is the `next` that lean/Macro.lean proves sound (`next_sound`)."""
        for blocks in [(5,), (3, 4), (2, 7, 9), (1, 1, 1, 2), (6, 2, 5), (8, 3, 10)]:
            for b in range(2, 40):
                got = macro.next_pass(blocks + (b,))
                ln = lean_next(list(reversed(blocks)), b - 1)
                if ln is None:
                    self.assertIsNone(got)
                    continue
                ls, n = ln
                self.assertEqual(got, tuple(reversed(ls)) + (n + 1,), (blocks, b))

    def test_any_tape(self):
        """next_pass on block lists that the run need not reach (odd blocks, blocks of 1), against direct runs."""
        import random
        rnd = random.Random(1)
        for _ in range(300):
            blocks = tuple(rnd.randint(1, 12) for _ in range(rnd.randint(1, 4))) + (rnd.randint(1, 40),)
            p = macro.next_pass(blocks)
            if p is not None:
                self.assertEqual(p, one_pass(blocks), blocks)

    def test_run(self):
        """Every pass start of the first 3*10^6 steps has single-0 separators, and next_pass agrees on all it covers."""
        agree, rec, mod3, most = macro.check(macro.pass_starts(3 * 10 ** 6))
        self.assertEqual((agree, rec, most), (81, 36, 4))

    def test_first_passes(self):
        """`blank_passes` in lean/Macro.lean: the first pass starts, and the fourth is the recursive case."""
        got = [bl for _, bl in macro.pass_starts(200)]
        self.assertEqual(got, [(2, 2), (2, 5), (4, 7), (10, 3)])
        self.assertEqual([macro.next_pass(b) for b in got], [(2, 5), (4, 7), (10, 3), None])

    def test_full_any_tape(self):
        """next_full (the `pass` of lean/Recur.lean) on random tapes with every last block, multiples of 3 included,
        against direct runs."""
        import random
        rnd = random.Random(2)
        covered = 0
        for _ in range(300):
            blocks = tuple(rnd.randint(1, 12) for _ in range(rnd.randint(1, 4))) + (3 * rnd.randint(1, 20),)
            p = macro.next_full(blocks)
            if p is not None:
                covered += 1
                self.assertEqual(p, one_pass(blocks), blocks)
        self.assertGreater(covered, 250)

    def test_full_run(self):
        """next_full gives every pass of the first 3*10^6 steps, the 36 recursive ones included."""
        seq = [bl for _, bl in macro.pass_starts(3 * 10 ** 6)]
        self.assertEqual(len(seq), 118)
        for a, b in zip(seq, seq[1:]):
            self.assertEqual(macro.next_full(a), b, a)

    def test_key_goes_down(self):
        """`astep_key` in lean/Finish.lean, along recursive passes from random tapes (blocks 0 and 1 allowed): the key
        goes down at every step; from tapes with every block at least 2 each pass finishes, and how far left of the
        original tape the head gets does not depend on j."""
        import random
        rnd = random.Random(5)
        for _ in range(150):
            ls = [rnd.randint(0, 20) for _ in range(rnd.randint(0, 5))]
            macro.reach(ls, 3 * rnd.randint(0, 12) + 2)
        for _ in range(60):
            ls = [rnd.randint(2, 30) for _ in range(rnd.randint(0, 6))]
            out = [macro.reach(ls, 3 * j + 2) for j in (0, 3, 10, 25)]
            self.assertTrue(all(r is not None and r != macro.HALT for r, _, _ in out), ls)
            self.assertEqual(len({e for _, _, e in out}), 1, ls)


class TestBlocks(unittest.TestCase):
    def test_simulator(self):
        """blocks.one_pass (the fast loop) agrees with the reference simulator and with next_pass."""
        import random
        rnd = random.Random(2)
        for _ in range(100):
            bl = tuple(rnd.randint(1, 12) for _ in range(rnd.randint(1, 4))) + (rnd.randint(1, 30),)
            self.assertEqual(blocks.one_pass(bl), one_pass(bl), bl)

    def test_run(self):
        """Every pass start of the first 3*10^6 steps is good."""
        seq = [bl for _, bl in macro.pass_starts(3 * 10 ** 6)]
        self.assertEqual(len(seq), 118)
        self.assertTrue(all(blocks.good(bl) for bl in seq))

    def test_only_3_and_6(self):
        """A good list whose next pass start is not good has last block 3 or 6 (lists of up to 3 blocks of 2..14)."""
        bad = blocks.exhaustive(14, 3)
        self.assertEqual({bl[-1] for bl, _ in bad}, {3, 6})
        self.assertIn(((2, 3), (8, 1)), bad)
        self.assertEqual(blocks.random_check(3, 300), [])

    def test_offsets(self):
        """The recursive pass (..., x, 3j) ends with last block 2j + c, c independent of j, c >= -1, -1 iff x = 2."""
        out = blocks.offsets(20, prefixes=((), (21,), (20, 22)), js=range(1, 8))
        self.assertTrue(all(len(v) == 1 for v in out.values()))
        self.assertTrue(all((min(v) == -1) == (x == 2) and min(v) >= -1 and not v & {1, 4} for (_, x), v in out.items()))

    def test_chain(self):
        """lean/Chain.lean, case A: a last block 3 after a block of at least 6 is followed by a safe pass start, with
        c = 0 (and u = 2) or c >= 3; the examples of good starts that halt."""
        bad, cu = blocks.chain(9, 3, 5, 300)
        self.assertEqual(bad, [])
        self.assertTrue(all(c == 0 and u == 2 or c >= 3 for c, u in cu))
        self.assertEqual(macro.next_full((3, 6)), (2, 7, 4))
        self.assertEqual(macro.next_full((2, 7, 4)), (2, 13, 1))
        self.assertEqual(macro.next_full((2, 2, 3)), (10, 1))

    def test_caseb(self):
        """lean/CaseB.lean: offset 0 exactly with two supply words; safe even starts that halt do so by case B, after a
        descent that safe_pass_shrink allows; the run keeps an even leftmost block and does not reach case B."""
        out = blocks.caseb(8, 60, 60, 10, 200)
        self.assertTrue(out["c0_iff_u2"] and out["shrink_ok"] and out["even"])
        self.assertEqual(out["via_b"], out["halts"])
        self.assertGreater(out["halts"], 0)
        self.assertEqual(out["case_b"], 0)
        self.assertEqual(blocks.path_of((16, 16), 10), [(16, 16), (26, 9), (6, 27, 6), (14, 27, 4), (14, 33, 1), blocks.HALT])
        self.assertTrue(blocks.is_case_b((6, 27, 6)))
        self.assertEqual(blocks.path_of((314, 54), 10)[-1], blocks.HALT)

    def test_descents(self):
        """lean/Bound.lean: the descents of the last block on the run shrink it by about 2/3 a pass."""
        lengths, deep, ratio = blocks.descents(300)
        self.assertEqual(max(lengths), 7)
        self.assertEqual(deep[0][1:], (7, 238, 12))
        self.assertGreater(ratio, 3)

    def test_residues(self):
        """notes, residues: by pass 2000 the run's (x, b) mod 18 and mod 27 already contain the residue class of every
        halting start found."""
        out = blocks.residues(2000, [18, 27])
        self.assertEqual(len(out[27][2]), len(blocks.HALTING_STARTS))
        self.assertEqual(len(out[18][2]), len(blocks.HALTING_STARTS))
        for h in blocks.HALTING_STARTS:
            self.assertEqual(blocks.path_of(h, 12)[-1], blocks.HALT)

    def test_formula(self):
        """lean/Formula.lean: `pre` once per list gives the next pass start of the recursive pass for every j >= u
        (blocks b + 2 ceil((p + j - u)/2), M; last block a + 2(p + j - u)), u <= 2, and for j = 1 < u the same last block."""
        rnd = random.Random(11)
        for _ in range(300):
            ls = [rnd.choice([rnd.randint(2, 12), rnd.randint(2, 60)]) for _ in range(rnd.randint(1, 5))]
            (a, b, *M), p, u = macro.pre(ls)
            self.assertLessEqual(u, 2)
            c = a + 2 * p - 2 * u
            self.assertGreaterEqual(c, -1)
            self.assertEqual(c == -1, ls[0] == 2)
            for j in range(1, 7):
                r = macro.pass_full(ls, 3 * j - 1)
                self.assertEqual(r[2] + 1, 2 * j + c, (ls, j))
                if j >= u:
                    m = p + j - u
                    strip = lambda l: list(l[:max([i + 1 for i, v in enumerate(l) if v] or [0])])
                    self.assertEqual(strip(r[1]), strip([b + 2 * ((m + 1) // 2)] + M), (ls, j))

    def test_tokens(self):
        """py/tokens.py: between A states `pre` eats two words, only `1 2` writes words (ending in 3 where the 2 was),
        and the count of irregular words plus blocks goes up only when the tape grows, by 1."""
        pairs, moves, bad = tokens.check(5, 800)
        self.assertEqual(bad, [])
        self.assertTrue(all(dt <= 0 for dt, grew in moves if not grew))
        self.assertIn((1, True), moves)
        self.assertEqual(set(pairs), {(2, 2), (2, 1), (2, 3), (1, 2), (3, 2), (3, 1), (3, 3)})
    def test_twoblock(self):
        """py/twoblock.py: pre1 and its step cost are pre([x]) for every x below 1,000; the stack block machine and
        the counted pass map agree with pass_full; from blank tape the counted map gives the step of
        blank_reaches_1e12 (lean/Count.lean)."""
        self.assertEqual(twoblock.verify(1000), 0)
        self.assertGreater(twoblock.check(300), 200)
        ls, n, S = twoblock.counted_run(8257, 8257, out=open(os.devnull, "w"))
        self.assertEqual((ls, n + 1, S), ([11866], 17246, 1000110302407))

    def test_symtrace(self):
        """py/symtrace.py: the symbolic classes of pre after one and two blocks agree with pre; one block has the
        single deeper branch x = 14 mod 18 of lean/TwoBlock.lean."""
        one = symtrace.classes(1)
        self.assertEqual(symtrace.check(one), 0)
        self.assertEqual(symtrace.summary(one)[1], [(14,)])
        two = [c for c in symtrace.classes(2, depth=4) if c[0][0] in (0, 8, 14)]
        self.assertEqual(symtrace.check(two), 0)

    def test_twoblock_lean(self):
        """The theorems of lean/TwoBlock.lean, transcribed (twoblock.lean_one), are the block machine's passes."""
        self.assertGreater(twoblock.check_lean(200, 20), 3800)

if __name__ == "__main__":
    unittest.main(verbosity=2)
