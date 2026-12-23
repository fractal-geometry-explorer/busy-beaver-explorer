"""Tests of tools/vass: patterns and the simulator agree with the Lean visit rules of a simple counter, the chain
edges are the two rules everyone can read off, backward coverability is right on small vector addition systems
(reachable with a replayable path, unreachable with a re-checked fixpoint), the accelerated forward run equals the
plain one, and widening only ever adds configurations.

usage: python3 tools/tests/test_vass.py     (a few seconds; no Lean, no compiler)
"""
import os
import random
import sys
import unittest
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "vass"))

import cover as C  # noqa: E402
import visitsys as V  # noqa: E402

INF = float("inf")
M = "1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---"
RULES = [("visit_L_1", "0^inf B> 1 (011)^v1+2 (1)^v2+2 0^inf", "0^inf C> (011)^v1+3 (1)^v2 0^inf", "6 * v1 + 14"),
         ("visit_L_2", "0^inf C> (011)^v0+2 (1)^v1+2 0^inf", "0^inf B> 1 (011)^v0+3 (1)^v1 0^inf", "6 * v0 + 18")]


def system():
    return V.System(M, [V.Rule(*r) for r in RULES])


def E(src, lo, hi, dst, A=None, b=None, res=()):
    if A is not None:
        A = [[F(x) for x in row] for row in A]
        b = [F(x) for x in b]
    return V.Edge(src, lo, hi, dst, A, b, res=res)


class TestPatterns(unittest.TestCase):
    def test_roundtrip(self):
        p = V.Pattern("0^inf A> (10)^v0+2 1 (10)^2*v2+1 0 (101)^v4 0 1 0^inf")
        for env in ({"v0": 0, "v2": 0, "v4": 0}, {"v0": 3, "v2": 2, "v4": 5}):
            envs, peek = p.match(p.instantiate(env))
            self.assertIn(env, envs)
            self.assertFalse(peek)

    def test_context(self):
        p = V.Pattern("L 0 (111)^v0 1 E> 0 0^inf")
        c = p.instantiate({"v0": 2}, lpad=(1, 0, 1))
        self.assertEqual(p.match(c)[0], [{"v0": 2}])
        q = V.Pattern("0^inf 0 (111)^v0 1 E> 0 0^inf")
        self.assertEqual(q.match(p.instantiate({"v0": 2})), ([], True))   # blank wanted, context given

    def test_rules_hold_on_the_machine(self):
        S = system()
        for r in S.rules:
            self.assertGreater(V.check_rule(S.table, r), 5)
        bad = V.Rule("bad", RULES[0][1], RULES[0][2], "6 * v1 + 13")
        with self.assertRaises(AssertionError):
            V.check_rule(S.table, bad)

    def test_lean_file_is_read(self):
        path = os.path.join(os.path.dirname(os.path.dirname(HERE)), "holdouts", M, "lean", "VisitRules.lean")
        if not os.path.exists(path):
            self.skipTest("no VisitRules.lean for " + M)
        rules = V.read_rules(path)
        # The file grows when the visit rules are regenerated (tools/ruledraft/cover.py); the two rules used here stay.
        got = [(r.lhs.text, r.rhs.text, r.steps_src) for r in rules]
        for r in RULES:
            self.assertIn(r[1:], got)


class TestSpecialize(unittest.TestCase):
    def test_context_written_out(self):
        # a rule that knows only the left part of the tape, and whole tapes of the "real run" with one junk word
        r = V.Rule("ctx", "0^inf B> 1 (011)^v1+2 (1)^v2+2 0 R", "0^inf C> (011)^v1+3 (1)^v2 0 R", "6 * v1 + 14")
        S = V.System(M, [r])
        confs = []
        for a, b in ((0, 0), (3, 1), (1, 5)):
            c = r.lhs.instantiate({"v1": a, "v2": b}, rpad=(1, 1, 0, 1))
            confs.append(V.Conf(c.state, c.left, c.right))            # the same cells, as a whole tape
        self.assertEqual(V.specialize(S, confs), 1)
        whole = S.rules[0]
        self.assertTrue(whole.full)
        self.assertEqual(whole.lhs.text, "0^inf B> 1 (011)^v1+2 (1)^v2+2 0 1 1 0 1 0^inf")
        self.assertEqual(V.check_rule(S.table, whole), 7)
        self.assertEqual(S.match(confs[1]), (0, [3, 1]))


class TestSystem(unittest.TestCase):
    def test_chain_edges(self):
        S = system().build()
        got = sorted((e.src, e.guard_text(S.names(e.src)), e.dst,
                      e.update_text(S.names(e.src), S.names(e.dst) if isinstance(e.dst, int) else []))
                     for e in S.edges)
        self.assertEqual(got, [(0, "0 <= v2 <= 1", "GAP", ""), (0, "v2 >= 2", 1, "v0 := v1 + 1, v1 := v2 - 2"),
                               (1, "0 <= v1 <= 1", "GAP", ""), (1, "v1 >= 2", 0, "v1 := v0 + 1, v2 := v1 - 2")])

    def test_exit_rule_and_the_real_run(self):
        S = system().build().close(seconds=30)
        even = [e for e in S.edges if e.src == 0 and e.lo[1] == e.hi[1] == 0]
        self.assertEqual(len(even), 1)
        self.assertEqual(even[0].update_text(S.names(0), S.names(1)), "v0 := 2, v1 := 3*v1 + 3")
        # the machine itself, from blank tape, to its first match and then along the counter system
        ini = S.find_init(100000)
        conf = S.rules[ini["mode"]].lhs.instantiate(dict(zip(S.names(ini["mode"]), ini["v"])))
        mode, v = ini["mode"], ini["v"]
        for _ in range(40):
            e = S.edge_at(mode, v)
            if not isinstance(e.dst, int):
                break
            r = S.rules[mode]
            if e.level == "chain":
                reason, _ = V.run(S.table, conf, r.steps(dict(zip(r.vars, v))))
                self.assertEqual(reason, "limit")
            else:
                V.run(S.table, conf, S.rules[mode].steps(dict(zip(r.vars, v))))
                dst, v2, _ = S.follow(conf, 10 ** 6)
                self.assertEqual((dst, v2), (e.dst, e.apply(v)))
            mode, v = e.dst, e.apply(v)
            want = S.rules[mode].lhs.instantiate(dict(zip(S.names(mode), v)))
            self.assertEqual(conf.key(), want.key())

    def test_fit(self):
        xs = [(a, b) for a in range(4) for b in range(4)]
        self.assertEqual(V.fit_affine(xs, [3 * a - b + 2 for a, b in xs]), ([F(3), F(-1)], F(2)))
        self.assertIsNone(V.fit_affine(xs, [a * b for a, b in xs]))


class TestCover(unittest.TestCase):
    def vas(self):
        # mode 0: a >= 1 -> a -= 1, b += 2 (stay); at any time -> mode 1; mode 1: b >= 3 -> b -= 3, c += 1 (stay)
        return [E(0, [1, 0, 0], [INF] * 3, 0, [[1, 0, 0], [0, 1, 0], [0, 0, 1]], [-1, 2, 0]),
                E(0, [0, 0, 0], [INF] * 3, 1, [[1, 0, 0], [0, 1, 0], [0, 0, 1]], [0, 0, 0]),
                E(1, [0, 3, 0], [INF] * 3, 1, [[1, 0, 0], [0, 1, 0], [0, 0, 1]], [0, -3, 1])]

    def brute(self, edges, mode, v, target, depth=60):
        seen, todo = set(), [(mode, tuple(v))]
        while todo and len(seen) < 20000:
            m, w = todo.pop()
            if (m, w) in seen:
                continue
            seen.add((m, w))
            if m == target[0] and all(l <= x <= h for l, x, h in zip(target[1], w, target[2])):
                return True
            for e in edges:
                if e.src == m and e.holds(w) and isinstance(e.dst, int):
                    todo.append((e.dst, tuple(e.apply(list(w)))))
        return False

    def test_coverability_matches_brute_force(self):
        edges = self.vas()
        rnd = random.Random(5)
        for _ in range(60):
            target = (1, [0, 0, rnd.randint(0, 4)], [INF] * 3)      # upward closed: c >= k in mode 1
            init = (0, [rnd.randint(0, 5), rnd.randint(0, 3), 0])
            r = C.backward(edges, [target], init)
            self.assertIn(r["status"], ("in-set", "unreachable"))
            self.assertTrue(r["exact"])
            self.assertEqual(r["status"] == "in-set", self.brute(edges, init[0], init[1], target))
            if r["status"] == "unreachable":
                self.assertIs(C.check_fixpoint(edges, r["boxes"], [target]), True)
            else:  # the path replays
                m, v = init
                for e in r["path"]:
                    self.assertTrue(e.src == m and e.holds(v))
                    m, v = e.dst, e.apply(v)
                self.assertTrue(m == 1 and v[2] >= target[1][2])

    def test_zero_test_target_needs_widening(self):
        # b -= 2 while b >= 2; door: b = 1. From even b the door is unreachable, but the exact search never ends.
        edges = [E(0, [2], [INF], 0, [[1]], [-2]), E(0, [1], [1], "HALT")]
        t = C.door_targets(edges, ("HALT",))
        self.assertEqual(C.backward(edges, t, (0, [10]), max_boxes=50)["status"], "unknown")
        r = C.backward(edges, t, (0, [10]), widen_after=3)
        self.assertEqual((r["status"], r["exact"]), ("in-set", False))   # widening lost the parity: no verdict
        r = C.backward(edges, t, (0, [0]), widen_after=3)
        self.assertEqual(r["status"], "unreachable")
        self.assertIs(C.check_fixpoint(edges, r["boxes"], t), True)

    def test_widening_only_adds(self):
        edges = self.vas() + [E(1, [0, 0, 0], [INF, 2, INF], 0, [[0, 0, 1], [0, 1, 0], [0, 0, 0]], [0, 0, 0])]
        t = [(1, [0, 1, 2], [0, 1, 2])]
        exact = C.backward(edges, t, None, max_boxes=300)
        wide = C.backward(edges, t, None, widen_after=2)
        self.assertEqual(wide["status"], "closed")
        for m, bs in exact["boxes"].items():
            for b in bs[:40]:
                self.assertTrue(any(C._inside(b["lo"], b["hi"], w["lo"], w["hi"]) for w in wide["boxes"][m]))

    def test_forward_acceleration(self):
        S = system().build().close(seconds=30)
        for v in ([18, 4], [5, 1001], [40, 20001]):
            a = C.forward(S.edges, 0, v, max_rules=10 ** 6, accel=True)
            b = C.forward(S.edges, 0, v, max_rules=10 ** 6, accel=False)
            self.assertEqual((a["status"], a["mode"], a["v"], a["rules"]), (b["status"], b["mode"], b["v"], b["rules"]))
        self.assertGreater(C.forward(S.edges, 0, [40, 20001])["jumps"], 0)

    def test_unbounded_cycle(self):
        edges = [E(0, [0, 3], [INF, INF], 0, [[1, 0], [0, 1]], [2, 0]), E(0, [0, 0], [INF, 2], "HALT")]
        self.assertIsNotNone(C.unbounded_cycle(edges, 0, [0, 5]))
        self.assertIsNone(C.unbounded_cycle(edges, 0, [0, 2]))
        down = [E(0, [0, 3], [INF, INF], 0, [[1, 0], [0, 1]], [2, -1]), E(0, [0, 0], [INF, 2], "HALT")]
        self.assertIsNone(C.unbounded_cycle(down, 0, [0, 50]))


if __name__ == "__main__":
    unittest.main()
