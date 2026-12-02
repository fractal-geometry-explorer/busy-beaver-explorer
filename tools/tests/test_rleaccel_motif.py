"""Tests of bbtools.rleaccel_motif (repeated words of mixed width as tape symbols): the accelerated run must agree
exactly with a direct run (state, tape, head position, step count), including the two holdouts on which
Iterated-Quick-Sim's motif RLE reported false halts (holdouts/recent-proofs/followup/iterated-quick-sim.md).

usage: python3 tools/tests/test_rleaccel_motif.py
"""
import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "py"))
sys.path.insert(0, HERE)

from bbtools.rleaccel import parse  # noqa: E402
from bbtools.rleaccel_motif import MotifSim, MotifMacro, _root  # noqa: E402
from test_rleaccel import MACHINES, BB5  # noqa: E402
from test_rleaccel_rec import direct_full, norm  # noqa: E402

# Iterated-Quick-Sim's motif RLE says these halt (at step 492 and after 440 loops); they run past 10^7 steps
IQS_FALSE_HALTS = ["1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---", "1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---"]
# holdouts on which words form and are absorbed early
WORDY = ["1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC", "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LC---",
         "1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA"]
OPTS = [dict(primitive=False, split=False), dict(primitive=True, split=False), dict(primitive=True, split=True)]


def motif_full(s):
    cs, h = s.tape_cells()
    return norm(s.q, "".join(map(str, cs)), h - (1 if s.d == -1 else 0))


class T(unittest.TestCase):
    def check(self, m, k, target, **opts):
        s = MotifSim(m, k, **opts)
        s.run(10 ** 9, stop=target)
        self.assertIsNone(s.halted, (m, k, opts))
        self.assertIsNone(s.nonhalt, (m, k, opts))
        self.assertEqual(motif_full(s), direct_full(m, s.steps), (m, k, opts))
        return s

    def test_iqs_false_halts(self):
        for m in IQS_FALSE_HALTS:
            for k in (1, 2, 3):
                for o in OPTS:
                    self.check(m, k, 300000, **o)

    def test_words_against_direct(self):
        folds = jumps = 0
        for m in WORDY:
            for k in (1, 2, 3):
                for o in OPTS:
                    s = self.check(m, k, 300000, **o)
                    folds += s.nfolds + s.nabsorbs
                    jumps += s.njumps
        self.assertGreater(folds, 1000)
        self.assertGreater(jumps, 1000)

    def test_plain_machines(self):
        for m in MACHINES:
            for k in (1, 2):
                self.check(m, k, 100000)

    def test_halt(self):
        for k in (1, 2, 3):
            s = MotifSim(BB5, k)
            s.run(10 ** 9)
            self.assertIsNotNone(s.halted)
            self.assertEqual(s.steps, 47176870)

    def test_word_transition(self):
        """a word's transition is the base machine run on its cells"""
        m = WORDY[0]
        T_ = parse(m)
        mm = MotifMacro(m, 2)
        for cells in [(1, 0, 1, 1, 0), (0, 1, 1), (1, 1, 1, 0, 1, 0, 1)]:
            w = mm.intern(cells)
            for q in range(6):
                for d in (1, -1):
                    r = mm.trans(q, w, d)
                    c, pos, qq, n = list(cells), 0 if d == 1 else len(cells) - 1, q, 0
                    while 0 <= pos < len(c) and n < 10000:
                        t = T_[(qq, c[pos])]
                        if t is None:
                            break
                        c[pos] = t[0]
                        pos += t[1]
                        qq = t[2]
                        n += 1
                    if n == 10000:
                        self.assertEqual(r[0], "loop")
                    elif r[0] == "ok":
                        self.assertEqual((mm.cells(r[1]), r[2], r[3], r[4]),
                                         (tuple(c), qq, 1 if pos >= len(c) else -1, n))
                    else:
                        self.assertEqual(r[0], "halt")
                        self.assertEqual(r[1], n + 1)

    def test_root(self):
        self.assertEqual(_root((1, 0, 1, 1, 0, 1)), (1, 0, 1))
        self.assertEqual(_root((1, 0, 1, 1)), (1, 0, 1, 1))
        self.assertEqual(_root((1, 1, 1)), (1,))


if __name__ == "__main__":
    unittest.main()
