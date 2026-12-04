"""Tests of bbtools.rleaccel_auto (best-mode driver: tournament of settings, conversions between block sizes, back
windows, motif tapes and rule options): after a conversion, and after running on from it, tape, state, head position
and step count must agree exactly with a direct run, and a replayed schedule must give the same run.

usage: python3 tools/tests/test_rleaccel_auto.py
"""
import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "py"))
sys.path.insert(0, HERE)

from bbtools.rleaccel_rec import label  # noqa: E402
from bbtools.rleaccel_reprobe import NotConvertible, same_tape, side_runs  # noqa: E402
from bbtools.rleaccel_auto import (parse, make_sim, convert_to, switches, auto, replay, halving, opening,  # noqa: E402
                                   sched_str, parse_sched)
from test_rleaccel_rec import direct_full, norm, BACK, LEVEL2, BB5  # noqa: E402
from test_rleaccel import MACHINES  # noqa: E402


def full(s):
    """state, tape and head index for any simulator, motif tapes included"""
    left, right = side_runs(s)
    lt = "".join("".join(map(str, c)) * n for c, n in left)[::-1]
    rt = "".join("".join(map(str, c)) * n for c, n in right)
    return norm(s.state(), lt + rt, len(lt) - (1 if s.d == -1 else 0))


class T(unittest.TestCase):
    def test_labels(self):
        for lab in ("1", "2b", "6b2", "3b3", "2m", "1m8", "4:a", "2b:os", "3m:s", "2b:c", "6b2:acs", "2:j", "8b3:cj"):
            self.assertEqual(label(make_sim(BB5, lab)), lab)
        self.assertEqual(parse("6b2:s"), (6, 2, 0, "s"))
        for bad in ("2bm", "2b2m", "x", "2:ao", "2:q"):
            with self.assertRaises(ValueError):
                parse(bad)

    def test_convert_against_direct(self):
        n = 0
        for m in BACK + LEVEL2 + MACHINES[:2]:
            for lab in ("1", "2b", "3b2", "2m", "4b3"):
                s = make_sim(m, lab)
                s.sched = [(0, lab)]
                s.run(10 ** 9, stop=50000 + 7919 * s.k)
                if s.steps > 10 ** 6 or s.halted is not None:
                    continue
                self.assertEqual(full(s), direct_full(m, s.steps), (m, lab))
                for t in switches(s, m, ks=(1, 2, 3, 5, 6), backs=(0, 1, 2, 3), motif=(1, 2)):
                    self.assertTrue(same_tape(s, t))
                    self.assertEqual(full(t), full(s), (m, lab, label(t)))
                    t.run(10 ** 9, stop=t.steps + 20000)
                    if t.halted is None:
                        self.assertEqual(full(t), direct_full(m, t.steps), (m, lab, label(t)))
                        n += 1
        self.assertGreater(n, 300)

    def test_options_variants(self):
        s = make_sim(LEVEL2[0], "2b")
        s.sched = [(0, "2b")]
        s.run(3000)
        labs = {label(t) for t in switches(s, LEVEL2[0], ks=(2,), backs=(1,), motif=())}
        self.assertEqual(labs, {"2b:a", "2b:o", "2b:s", "2b:c", "2b:g", "2b:j"})
        t = convert_to(s, "2b:a", LEVEL2[0])
        labs = {label(x) for x in switches(t, LEVEL2[0], ks=(2,), backs=(1,), motif=())}
        self.assertEqual(labs, {"2b", "2b:o", "2b:as", "2b:ac", "2b:ag", "2b:aj"})
        self.assertEqual(parse("2:gj"), (2, 0, 0, "j"))

    def test_bb5_halts_after_conversions(self):
        s = make_sim(BB5, "2b")
        s.sched = [(0, "2b")]
        n = 0
        for at, want in ((2 * 10 ** 5, "3b2"), (10 ** 6, "2m"), (5 * 10 ** 6, "6b3:s"), (2 * 10 ** 7, "4")):
            s.run(10 ** 9, stop=at)
            self.assertIsNone(s.halted)
            for lab in (want, "2m", "3b2", "6b3:s", "4", "1b3", "2b2:a", "1"):    # the wanted setting, else one that fits
                if lab == label(s):
                    continue
                try:
                    s = convert_to(s, lab, BB5)
                    n += 1
                    break
                except NotConvertible:
                    pass
        self.assertGreaterEqual(n, 3)
        s.run(10 ** 9)
        self.assertIsNotNone(s.halted)
        self.assertEqual(s.steps, 47176870)
        again = replay(BB5, parse_sched(sched_str(s.sched)), 10 ** 9)
        self.assertEqual((again.steps, again.halted is not None), (47176870, True))

    def test_bb5_auto(self):
        s = auto(BB5, 20.0, open_budget=4.0)
        self.assertIsNotNone(s.halted)
        self.assertEqual(s.steps, 47176870)

    def test_halving_ranks(self):
        sims = opening(BACK[0], ks=(1, 2, 6), backs=(0, 1), motif=(1,))
        ranked = halving(sims, 2.0)
        self.assertEqual(len(ranked), len(sims))
        self.assertGreaterEqual(ranked[0].steps, max(s.steps for s in ranked[1:]) if ranked[0].halted is None else 0)

    def test_auto_replay(self):
        for m in (BACK[1], LEVEL2[0]):
            s = auto(m, 6.0, window=1.0, open_budget=1.5, race_budget=0.6)
            self.assertEqual(s.sched[0][0], 0)
            if s.halted is None and s.nonhalt is None:
                again = replay(m, parse_sched(sched_str(s.sched)), s.nmacro)
                self.assertEqual(again.steps, s.steps)
                self.assertTrue(same_tape(s, again))
            if s.steps < 2 * 10 ** 6:
                self.assertEqual(full(s), direct_full(m, s.steps))


if __name__ == "__main__":
    unittest.main()
