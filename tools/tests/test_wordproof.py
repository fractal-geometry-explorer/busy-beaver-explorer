"""Tests of tools/tqs/wordproof.py (symbolic proofs of word-run tape rules).

* the normal form is sound: a half and its normal form give the same cells at random parameter values;
* the PR 82 open machine's 21 macro rules and 6 scan rules are all proved, and each proved step count agrees with
  direct simulation from random far parts;
* mutations: a wrong target (state, one cell, one run count, one extra copy of a word) or a changed machine
  transition must not be proved.

usage: python3 tools/tests/test_wordproof.py   (a few seconds)
"""
import os
import random
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "tqs"))

import pr82_open_rules as P  # noqa: E402
import wordproof as W  # noqa: E402
from kernel import add, var  # noqa: E402

PARAMS = {p: P.PARAMS[p] for p in "nmkb"}


def random_half(rnd):
  items = []
  for _ in range(rnd.randint(0, 6)):
    if rnd.random() < 0.5:
      items.append(rnd.randint(0, 1))
    else:
      w = tuple(rnd.randint(0, 1) for _ in range(rnd.randint(1, 4)))
      c = rnd.choice([0, 1, 2, var(0), add(var(0), 1), add(var(1), 2), add(var(0), var(1))])
      items.append(W.run(w, c))
  return items


class NormalForm(unittest.TestCase):
  def test_sound(self):
    rnd = random.Random(1)
    for _ in range(3000):
      items = random_half(rnd)
      end = rnd.choice([W.REST, W.ZERO])
      nf, _ = W.normal_half(items, end)
      for _ in range(3):
        sig = {0: rnd.randint(0, 4), 1: rnd.randint(0, 4)}
        a = W.expand_half(items, sig)
        b = W.expand_half(list(nf), sig)
        if end == W.ZERO:
          w = max(len(a), len(b))
          a, b = a + [0] * (w - len(a)), b + [0] * (w - len(b))
        self.assertEqual(a, b, (items, nf, sig))


class OpenMachineRules(unittest.TestCase):
  def test_all_proved_and_simulated(self):
    prover = W.Prover(P.OPEN)
    for kind, table, build in (("rule", P.RULES, P.rule_configs), ("scan", P.SCANS, P.scan_configs)):
      for name in table:
        X, Y = build(name, P.sym_args())
        res = W.prove_rule(prover, X, Y, PARAMS)
        self.assertTrue(res.ok, (name, res.error))
        bad = P.simulate_check(kind, name, P.steps_function(res, "nmkb"), trials=15)
        self.assertEqual(bad, [], name)

  def mutants(self, Y, rnd):
    out = []
    Z = Y.copy()
    Z.q = (Z.q + 1) % 6
    out.append(("state", Z))
    for side in (0, 1):
      lits = [i for i, x in enumerate(Y.halves[side]) if not W.is_run(x)]
      if lits:
        Z = Y.copy()
        i = rnd.choice(lits)
        Z.halves[side][i] = 1 - Z.halves[side][i]
        out.append((f"cell {side}:{i}", Z))
      runs = [i for i, x in enumerate(Y.halves[side]) if W.is_run(x)]
      if runs:
        Z = Y.copy()
        i = rnd.choice(runs)
        _, w, c = Z.halves[side][i]
        Z.halves[side][i] = W.run(w, add(c, 1))
        out.append((f"count {side}:{i}", Z))
    return out

  def test_mutated_targets_fail(self):
    rnd = random.Random(2)
    prover = W.Prover(P.OPEN, max_moves=3000)
    n = 0
    for table, build in ((P.RULES, P.rule_configs), (P.SCANS, P.scan_configs)):
      for name in table:
        X, Y = build(name, P.sym_args())
        for what, Z in self.mutants(Y, rnd):
          if Z.normal() == Y.normal():
            continue  # the mutation did not change the configuration
          res = W.prove_rule(prover, X, Z, PARAMS)
          self.assertFalse(res.ok, (name, what))
          n += 1
    self.assertGreater(n, 60)

  def test_changed_machine_fails(self):
    # flip the written symbol of one transition at a time: each change used by a rule must break it
    rows = P.OPEN.split("_")
    broken = 0
    for qi, row in enumerate(rows):
      for s in range(2):
        cell = row[3 * s : 3 * s + 3]
        if cell == "---":
          continue
        new = str(1 - int(cell[0])) + cell[1:]
        tm = "_".join(r if j != qi else row[: 3 * s] + new + row[3 * s + 3 :] for j, r in enumerate(rows))
        prover = W.Prover(tm, max_moves=3000)
        fails = 0
        for name in P.RULES:
          X, Y = P.rule_configs(name, P.sym_args())
          fails += not W.prove_rule(prover, X, Y, PARAMS).ok
        self.assertGreater(fails, 0, tm)
        broken += 1
    self.assertEqual(broken, 11)


if __name__ == "__main__":
  unittest.main()
