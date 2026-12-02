"""Tests of bbtools.rleaccel_reprobe (converting an rleaccel_rec run to another block size / back-symbol setting):
after a conversion, and after running on from it, tape, state, head position and step count must agree exactly with a
direct run.

usage: python3 tools/tests/test_rleaccel_reprobe.py
"""
import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "py"))
sys.path.insert(0, HERE)

from bbtools.rleaccel_rec import RecSim  # noqa: E402
from bbtools.rleaccel_reprobe import (convert, NotConvertible, same_runs, same_tape, regroup, replay,  # noqa: E402
                                      candidates, adaptive)
from test_rleaccel_rec import accel_full, direct_full, BACK, LEVEL2, BB5  # noqa: E402
from test_rleaccel import MACHINES  # noqa: E402


class T(unittest.TestCase):
    def test_convert_against_direct(self):
        n = 0
        for m in BACK + LEVEL2 + MACHINES[:3]:
            for k, b in ((1, False), (2, True), (3, False), (4, True), (6, True)):
                s = RecSim(m, k, back=b)
                s.run(10 ** 9, stop=60000 + 7919 * k)
                if s.steps > 10 ** 6:
                    continue
                for k2 in (1, 2, 3, 5, 6, 8):
                    for b2 in (False, True):
                        try:
                            t = convert(s, k2, b2, m)
                        except NotConvertible:
                            continue
                        self.assertEqual(accel_full(t), accel_full(s))
                        t.run(10 ** 9, stop=t.steps + 30000)
                        self.assertIsNone(t.halted)
                        self.assertEqual(accel_full(t), direct_full(m, t.steps), (m, k, b, k2, b2))
                        n += 1
        self.assertGreater(n, 300)

    def test_bb5_halts_after_conversions(self):
        s = RecSim(BB5, 2, back=True)
        n = 0
        for at, want in ((20000, (3, False)), (60000, (6, True)), (150000, (1, True)), (300000, (4, False))):
            s.run(at)
            # the wanted setting, else the first one the tape converts to
            for k2, b2 in [want] + [(k, b) for k in (2, 4, 6, 12, 1, 3) for b in (True, False)]:
                if (k2, b2) == (s.k, s.back):
                    continue
                try:
                    s = convert(s, k2, b2, BB5)
                    n += 1
                    break
                except NotConvertible:
                    pass
        self.assertGreaterEqual(n, 3)
        s.run(10 ** 9)
        self.assertIsNotNone(s.halted)
        self.assertEqual(s.steps, 47176870)

    def test_same_runs(self):
        a = [((1, 0), 50), ((1,), 3)]
        self.assertTrue(same_runs(a, [((1, 0, 1, 0), 25), ((1, 1, 1), 1)]))
        self.assertTrue(same_runs(a, a + [((0, 0), 7)]))           # zeros at the end are the blank tape
        self.assertFalse(same_runs(a, [((1, 0), 49), ((1, 1), 1), ((1,), 2)]))
        self.assertFalse(same_runs(a, [((1, 0), 50), ((1,), 2)]))

    def test_regroup(self):
        # (10)^1000 1^7 in blocks of 4: 1010^500, then 1111, 111 + a zero
        self.assertEqual(regroup([((1, 0), 1000), ((1,), 7)], 4), [((1, 0, 1, 0), 500), ((1, 1, 1, 1), 1),
                                                                  ((1, 1, 1, 0), 1)])
        with self.assertRaises(NotConvertible):
            regroup([((1, 0), 10 ** 6)], 3)         # period 2 does not divide 3

    def test_replay_matches(self):
        m = LEVEL2[0]
        sched = [(0, "2"), (30000, "4b"), (60000, "6")]
        s = replay(m, sched, 90000)
        t = RecSim(m, 2)
        t.run(30000)
        t = convert(t, 4, True, m)
        t.run(60000)
        t = convert(t, 6, False, m)
        t.run(90000)
        self.assertTrue(same_tape(s, t))
        if s.steps < 10 ** 6:
            self.assertEqual(accel_full(s), direct_full(m, s.steps))

    def test_candidates_and_adaptive(self):
        s = RecSim(BACK[1], 2)
        s.run(5000)
        cs = candidates(s, BACK[1])
        self.assertGreater(len(cs), 5)
        self.assertTrue(all(c.steps == s.steps for c in cs))
        r, sched = adaptive(BACK[1], 4.0, window=1.0, probe_budget=0.5, first_probe=0.5)
        self.assertEqual(sched[0][0], 0)
        if r.halted is None and r.nonhalt is None:
            again = replay(BACK[1], sched, r.nmacro)
            self.assertEqual(again.steps, r.steps)


if __name__ == "__main__":
    unittest.main()
