"""Tests of tools/py/pdsexit/generic.py: post* for a pushdown system given by a rule function, the one-counter
front end against brute force, and the two F09 models built on it
(holdouts/1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC/py/onecounter.py, terrain.py, cluster.py).

usage: python3 tools/tests/test_pdsexit_generic.py
"""
import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, 'tools', 'py', 'pdsexit'))
sys.path.insert(0, os.path.join(ROOT, 'holdouts', '1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC', 'py'))

import generic  # noqa: E402


class TestCounter(unittest.TestCase):
    def toy(self):
        # states a, b; in a: n -> n - 1 to b; in b: n -> n + 2 to a, but at n == 1 an event (below G0)
        G0 = 2

        def step(s, n):
            if s == 'b' and n == 1:
                return ('event', 'hit1')
            return ('b', n - 1) if s == 'a' and n > 0 else (('a', n + 2) if s == 'b' else ('event', 'zero'))

        def big(s):
            return ('b', -1) if s == 'a' else ('a', 2)
        return step, big, G0

    def brute(self, step, starts, limit=30):
        seen, fr, ev = set(starts), list(starts), set()
        while fr:
            s, n = fr.pop()
            r = step(s, n)
            if r[0] == 'event':
                ev.add(r[1])
                continue
            if r[1] <= limit and r not in seen:
                seen.add(r)
                fr.append(r)
        return seen, ev

    def test_against_brute_force(self):
        step, big, G0 = self.toy()
        rules = generic.counter_wrap(step, big, G0)
        starts = generic.counter_starts(['a'], 0, G0)
        rel, events = generic.poststar(rules, starts)
        vals = generic.counter_values(rel, G0, 20)
        seen, ev = self.brute(step, [('a', n) for n in range(0, 21)])
        for s in ('a', 'b'):
            self.assertEqual([n for n in vals.get(s, []) if n <= 15], sorted(n for (t, n) in seen if t == s and n <= 15))
        self.assertEqual(set(events), ev)
        n, bad = generic.check_closed(rules, starts, rel, ['X', '_'])
        self.assertEqual(bad, [])


class TestF09(unittest.TestCase):
    def test_pairs(self):
        import onecounter as o
        rules = generic.counter_wrap(o.step, o.big, o.G0)
        starts = generic.counter_starts(o.PAIRS, 0, o.G0)
        rel, events = generic.poststar(rules, starts)
        states = {p[0] for p in generic.reachable_controls(rel) if not isinstance(p[0][0], tuple)}
        self.assertEqual(len([s for s in states if len(s) == 3]), 26)
        self.assertEqual(len([s for s in states if len(s) == 2]), 23)
        self.assertEqual(list(events), ['1/33 -> c=4 nothing'])
        self.assertEqual(generic.check_closed(rules, starts, rel, ['X', '_'])[1], [])

    def test_terrain(self):
        import terrain as t
        rel, events, runs = t.main()
        self.assertEqual(events, {})
        self.assertEqual(len(runs), 544)
        self.assertGreater(t.validate(20, 200), 1000)

    def test_cluster_step(self):
        import cluster as cl
        self.assertGreater(cl.validate(8, 120), 300)


if __name__ == '__main__':
    unittest.main()
