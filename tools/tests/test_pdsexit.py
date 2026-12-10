"""Tests of tools/py/pdsexit: the regex helpers, the post* engine against the eng3 results for
1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE--- (exits C, A at K = 7; C only at K = 8, with the same automaton sizes),
the independent closure check, the Lean certificate's Python twin, plain runs of random machines against the
over-approximation, and the Zone driver on 1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD (no uncovered meeting at K = 8).

usage: python3 tools/tests/test_pdsexit.py
"""
import itertools
import os
import random
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), 'py', 'pdsexit'))

import pds  # noqa: E402
import regex  # noqa: E402
import lean  # noqa: E402
import pdsexit  # noqa: E402
import zone  # noqa: E402
import zonecert  # noqa: E402

M103424 = '1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---'


class TestRegex(unittest.TestCase):
    def test_prefixes(self):
        self.assertEqual(regex.prefixes('11(0(0|1)*)?', 4), ['1100', '1101'])
        self.assertEqual(regex.prefixes('1', 3), ['100'])
        self.assertEqual(regex.prefixes('1', 3, '_'), ['1__'])
        self.assertEqual(len(regex.prefixes('.*', 3, '.')), 8)

    def test_rev_dfa(self):
        d, s, acc = regex.rev_dfa('0011101*')

        def ok(w):
            x = s
            for c in reversed(w):
                x = d[(x, c)]
            return x in acc
        self.assertTrue(ok('001110') and ok('00111011'))
        self.assertFalse(ok('00111010') or ok('1001110'))


class TestWall(unittest.TestCase):
    def run_k(self, k):
        return pdsexit.run(M103424, 'B', '110101010', '1(0(0|1)*)?', k)

    def test_eng3_numbers(self):
        for k, n, ex in ((4, 572, ['A', 'C']), (7, 3426, ['A', 'C']), (8, 6557, ['C'])):
            m, starts, rel, exits, halts = self.run_k(k)
            self.assertEqual((len(rel), exits), (n, ex))
            self.assertTrue(halts)

    def test_check_and_cert(self):
        m, starts, rel, exits, halts = self.run_k(8)
        n, bad = pds.check_closed(m, 8, starts, rel, {'C'}, True)
        self.assertEqual(bad, [])
        edges, bots, ctl, nst = lean.build(rel)
        self.assertEqual((nst, len(edges), len(ctl)), (109, 405, 1098))
        self.assertEqual(lean.py_check(m, 8, edges, bots, ctl, {'C'}, True), [])
        self.assertNotEqual(lean.py_check(m, 8, edges, bots, ctl, {'C'}, False), [])
        m7, s7, rel7, _, _ = self.run_k(7)
        e7, b7, c7, _ = lean.build(rel7)
        self.assertNotEqual(lean.py_check(m7, 7, e7, b7, c7, {'C'}, True), [])

    def test_random_runs_covered(self):
        """Plain runs from random starts of the family never leave in a state the analysis excludes."""
        rnd = random.Random(1)
        m = pds.Machine(M103424)
        for _ in range(300):
            tail = [0] + [rnd.randint(0, 1) for _ in range(rnd.randint(0, 12))] if rnd.random() < 0.9 else []
            left = list('01010101')  # wall side, far end first
            pos = len(left)
            tape = left + ['1', '1'] + [str(x) for x in tail] + ['0'] * 200
            q = 'B'
            for _ in range(20000):
                if pos < 0:
                    self.assertEqual(q, 'C')
                    break
                if pos >= len(tape) - 1:
                    break
                r = m.rules.get((q, tape[pos]))
                if r is None:
                    break
                w, mv, q = r
                tape[pos] = w
                pos += 1 if mv == 'R' else -1


class TestZone(unittest.TestCase):
    def test_176107(self):
        res = zone.analyse(zone.CONFIGS['176107'], 8)
        self.assertEqual(dict(res['stuck']), {})
        res6 = zone.analyse(zone.CONFIGS['176107'], 6)
        self.assertNotEqual(dict(res6['stuck']), {})

    def test_176107_cert(self):
        cfg = zone.CONFIGS['176107']
        cert = zonecert.build(cfg, 7)
        ch = zonecert.Check(cfg, 7, cert)
        n, bad = ch.all()
        self.assertEqual(bad, [])
        self.assertEqual(n, 4404)
        tails = [''.join(t) for n_ in range(4) for t in itertools.product('01', repeat=n_)]
        self.assertEqual([x for c in (1, 2, 3) for x in ch.starts(c, tails)], [])


if __name__ == '__main__':
    unittest.main()
