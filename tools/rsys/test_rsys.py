#!/usr/bin/env python3
"""Tests of the rsys runner: python3 tools/rsys/test_rsys.py"""
import json
import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import rsys  # noqa: E402

EX = os.path.join(HERE, "examples")


def mk(d):
    base = {"format": "rsys/0.1", "name": "t", "machine": None}
    base.update(d)
    return rsys.System(json.loads(json.dumps(base)))


TOY_CYCLE = {"counters": ["x", "y"], "stacks": {"S": {"default": 0}}, "modes": ["A", "B"],
             "init": {"mode": "A", "counters": {"x": 0, "y": 0}, "stacks": {"S": [1, 2]}},
             "rules": [{"name": "a", "mode": "A", "pop": {"S": ["t"]}, "set": {"x": "x+3"}, "push": {"S": ["t+2"]},
                        "to": "B", "steps": "x+t"},
                       {"name": "b", "mode": "B", "guard": "x % 3 == 0 and x >= 3", "set": {"y": "y+1"}, "to": "A",
                        "steps": "4"},
                       {"name": "h", "mode": "B", "to": "HALT"}]}


class T(unittest.TestCase):
    def test_examples_check(self):
        for f in sorted(os.listdir(EX)):
            s = rsys.load(os.path.join(EX, f))
            self.assertTrue(rsys.check(s))

    def test_accel_matches_plain(self):
        d = {"counters": ["x", "y"], "stacks": {"S": {"default": 0}}, "modes": ["A", "B"],
             "init": {"mode": "A", "counters": {"x": 100005, "y": 0}, "stacks": {"S": [1, 2]}},
             "rules": [{"name": "drain", "mode": "A", "guard": "x >= 3", "set": {"x": "x-3", "y": "y+1"}, "to": "A",
                        "steps": "2*x*x+1"},
                       {"name": "flip", "mode": "A", "pop": {"S": ["t"]}, "set": {"x": "2*y + t + 7", "y": "0"},
                        "push": {"S": ["t+1"]}, "to": "B", "steps": "5"},
                       {"name": "b", "mode": "B", "guard": "x % 2 == 0", "to": "HALT", "steps": "0"},
                       {"name": "b2", "mode": "B", "to": "A", "steps": "1"}]}
        res = []
        for acc in (True, False):
            r = rsys.Runner(mk(d), accel=acc)
            for _ in range(10 ** 6):
                if not r.step():
                    break
            res.append((r.result, r.nrules, r.steps, r.steps_exact))
        self.assertEqual(res[0], res[1])
        self.assertTrue(res[0][3])

    def test_cycle_found_and_rejected(self):
        res = rsys.find_cycles(mk(TOY_CYCLE), 2000)
        self.assertEqual(res["kind"], "translated_cycle")
        self.assertEqual(res["delta"]["counters"], {"x": 3, "y": 1})
        bad = json.loads(json.dumps(TOY_CYCLE))
        bad["rules"][1]["guard"] = "x <= 30"
        self.assertEqual(rsys.find_cycles(mk(bad), 2000)["kind"], "halt")

    def test_absint_shield(self):
        s = rsys.load(os.path.join(EX, "shield-toy.rsys.json"))
        self.assertFalse(rsys.absint(s, 4, 4, 2)["halt_reachable"])
        self.assertTrue(rsys.absint(s, 4, 3, 2)["halt_reachable"])

    def test_absint_sound_on_halting_system(self):
        # whenever the concrete run halts, the abstract run must reach a halt door
        r = rsys.Runner(mk(TOY_CYCLE.copy() | {"rules": TOY_CYCLE["rules"][:1] + [
            {"name": "b", "mode": "B", "guard": "x <= 30", "set": {"y": "y+1"}, "to": "A"},
            {"name": "h", "mode": "B", "to": "HALT"}]}))
        while r.step():
            pass
        self.assertEqual(r.result[0], "halt")
        s = r.s
        for T_, m in ((4, 2), (8, 6), (40, 12)):
            self.assertTrue(rsys.absint(s, T_, m, 2)["halt_reachable"])

    def test_transducer(self):
        d = {"counters": ["c"], "stacks": {"S": {"default": None}}, "modes": ["A"],
             "init": {"mode": "A", "counters": {"c": 0}, "stacks": {"S": [1, 0, 1, 1]}},
             "transducers": {"xor": {"start": "p0", "dir": "top_to_bottom",
                                     "rules": [{"state": "p0", "guard": "e == 0", "out": ["0"], "to": "p0"},
                                               {"state": "p0", "guard": "e == 1", "out": ["1"], "to": "p1"},
                                               {"state": "p1", "guard": "e == 0", "out": ["1"], "to": "p1"},
                                               {"state": "p1", "guard": "e == 1", "out": ["0"], "to": "p0"}],
                                     "end": {"p0": [], "p1": ["1"]}}},
             "rules": [{"name": "t", "mode": "A", "guard": "c < 3", "set": {"c": "c + 1"}, "transduce": {"S": "xor"},
                        "to": "A"},
                       {"name": "h", "mode": "A", "pop": {"S": ["x"]}, "guard": "x == 7", "to": "HALT"}]}
        s = mk(d)
        cfg = s.init_cfg()
        _, cfg, _, _ = s.step(cfg)
        self.assertEqual(cfg.stacks[0], (1, 1, 0, 1, 1))   # running xor of 1,0,1,1 is 1,1,0,1; ends in p1: emits 1
        _, cfg, _, _ = s.step(cfg)
        self.assertEqual(cfg.stacks[0], (1, 0, 0, 1, 0))   # running xor of 1,1,0,1,1; ends in p0: nothing
        rep = rsys.absint(s, 4, 2, 2)
        self.assertTrue(rep["closed"])
        self.assertFalse(rep["halt_reachable"])            # elements stay in {0, 1}, never 7

    def test_encode_stacks(self):
        d = {"counters": ["a"], "stacks": {"L": {"default": None}, "R": {"default": None}}, "modes": ["A"],
             "init": {"mode": "A", "counters": {"a": 2}, "stacks": {"L": [1, 3], "R": [2, 0]}},
             "rules": [{"name": "h", "mode": "A", "to": "HALT"}],
             "tape": {"A": ["0^inf", {"stack": "L", "elem": "1^(e) 0"}, "1^a", "C>", "0",
                            {"stack": "R", "elem": "0 1^(e)"}, "0^inf"]}}
        s = mk(d)
        cells, h, st = rsys.encode(s, s.init_cfg())
        # L top (1) is next to the head: 1110 10 ; then 1^2 ; head on the 0 ; then R top first: 011 0
        self.assertEqual("".join(map(str, cells)), "1110" + "10" + "11" + "0" + "011" + "0")
        self.assertEqual(h, 8)
        self.assertEqual(st, "C")

    def test_validate_antihydra(self):
        s = rsys.load(os.path.join(EX, "antihydra-sweep.rsys.json"))
        rep = rsys.validate(s, 200)
        self.assertTrue(rep["ok"], rep)
        self.assertEqual(rep["rules"], 200)

    def test_validate_catches_wrong_rule(self):
        d = json.load(open(os.path.join(EX, "antihydra-sweep.rsys.json")))
        d["rules"][0]["set"]["b"] = "b + 2"
        rep = rsys.validate(rsys.System(d), 50, budget=10 ** 5)
        self.assertFalse(rep["ok"])

    def test_canon_invariant_under_renaming(self):
        a = mk(TOY_CYCLE)
        d = json.loads(json.dumps(TOY_CYCLE).replace('"A"', '"P"').replace('"B"', '"Q"'))
        d["rules"] = [dict(r, name=r["name"] + "x") for r in d["rules"]]
        self.assertEqual(rsys.canon(a)[1], rsys.canon(mk(d))[1])


if __name__ == "__main__":
    unittest.main()
