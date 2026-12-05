"""Prove the PR 82 engine's 21 macro rules and 6 scan rules for the open
machine 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA, for all parameter values.

The rules are stated (as in the engine's rules.py and scans.py) in the frame
of the source machine 1RB1RA_1LC0RE_1LD1LB_1RA0LE_1RA0LF_0LB---. The open
machine is run in its mirrored table 1LB1RD_1LC0RA_0LD1LB_1LE0LF_0RA1RE_---0LA,
and a source configuration maps to the open machine by putting a 1 in front of
the right half and renaming states A -> E, B -> B, C -> C:

  CfgR  l {A}> 0100 r   becomes   l {E}> 10100 r
  CfgL  l <{B} 1 r      becomes   l <{B} 11 r
  CfgJ  l <{C} 100 r    becomes   l <{C} 1100 r

Usage:
  python3 pr82_open_rules.py [--against DIR] [--json OUT]

--against DIR cross-checks the statements below against the engine's own
rules.py/scans.py in DIR, by building both at random parameter values and
comparing the open-machine tapes cell by cell.
"""

from __future__ import annotations

import argparse
import json
import random
import sys

from kernel import LEFT, RIGHT, Poly, add, mul, norm, subst, var
from wordproof import REST, ZERO, Config, Prover, expand_half, is_run, prove_rule, run

OPEN = "1LB1RD_1LC0RA_0LD1LB_1LE0LF_0RA1RE_---0LA"
OPEN_TNF = "1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA"
PARAMS = {"n": 0, "m": 1, "k": 2, "b": 3}
QMAP = {"A": 4, "B": 1, "C": 2}  # source state -> open-machine state (E, B, C)

# --------------------------------------------------------------------------
# Symbolic words: the rule lambdas below run unchanged on these objects.
# --------------------------------------------------------------------------


class Cnt:
  def __init__(self, p):
    self.p = p

  def __add__(self, o):
    return Cnt(add(self.p, o.p if isinstance(o, Cnt) else o))

  __radd__ = __add__

  def __mul__(self, o):
    if isinstance(o, int):
      return Cnt(mul(self.p, o))
    return NotImplemented

  def __rmul__(self, o):
    if isinstance(o, int):
      return Cnt(mul(self.p, o))
    if isinstance(o, list):
      return Seq([run(o, self.p)])
    return NotImplemented


class Seq:
  """A word with runs: items as in wordproof halves, in tape order."""

  def __init__(self, items):
    self.items = list(items)

  def __add__(self, o):
    return Seq(self.items + as_items(o))

  def __radd__(self, o):
    return Seq(as_items(o) + self.items)


def as_items(w):
  if isinstance(w, Seq):
    return list(w.items)
  return list(w)


def mulw(w, c):
  """w*c for a list w and an int or Cnt c."""
  return c.__rmul__(w) if isinstance(c, Cnt) else w * c


def D(n):
  return [1] + mulw([1, 1], n) + [0, 0]


def S(n):
  return [1] + mulw([0, 1], 1 + n)


def PL(n):
  return mulw([1, 0], n + 4) + mulw([1, 1], n) + S(0) + S(0)


# The engine's statements (rules.py), source frame:
# f(n,m,k,b) -> (lpushX, modeX, rwordsX, lpushY, modeY, rwordsY, override)
# lpush words are pushed in order on the left half (the last one nearest the
# head), each with its first cell nearest the head; rwords follow the mode's
# prefix on the right half.
MODE = {"R": ("A", True, [0, 1, 0, 0]), "L": ("B", False, [1]), "J": ("C", False, [1, 0, 0])}
RULES = {}


def rule(name, f):
  RULES[name] = f


rule("right", lambda n, m, k, b: ([], "R", [D(n)], [S(n)], "R", [], None))
rule("left", lambda n, m, k, b: ([S(n)], "L", [], [], "L", [D(n)], None))
rule("blank", lambda n, m, k, b: ([], "R", [[0, 0, 0]], [], "L", [D(0), D(0)], None))
rule("even", lambda n, m, k, b: ([], "R", [mulw([1, 1], 1 + n), [0, 0]], [], "L", [D(1 + n), [1, 0]], None))
rule("restart", lambda n, m, k, b: ([[1, 1, 1], mulw([1, 0], 1 + b)], "L", [], [mulw([1, 0], 1 + b)], "R", [], None))
rule("overflow2", lambda n, m, k, b: ([[1, 1], mulw([1, 0], 1 + b)], "L", [], [mulw([1, 1], 1 + b), mulw([1, 0], 2)], "R", [[1]], "zero"))
rule("overflow1", lambda n, m, k, b: ([[1], mulw([1, 0], 1 + b)], "L", [D(n)], [mulw([1, 1], b), mulw([1, 0], n + 2)], "R", [[1, 0]], "zero"))
rule("collision", lambda n, m, k, b: ([[0, 0, 1, 1, 0, 1]], "L", [], [], "J", [[1, 1, 1, 1]], None))
rule("leftJ", lambda n, m, k, b: ([S(n)], "J", [], [], "L", [D(1 + n)], None))
rule("turnB", lambda n, m, k, b: ([[1, 1]], "L", [D(n)], [mulw([1, 0], 1 + n)], "R", [], None))
rule("turnJ", lambda n, m, k, b: ([[1, 1, 1], mulw([1, 0], b)], "J", [], [mulw([1, 0], 1 + b)], "R", [], None))
rule("finishP", lambda n, m, k, b: ([S(0), [0, 1], mulw([1, 0], 1 + b)], "L", [], [], "J", [D(1 + b)], None))
rule("defect0", lambda n, m, k, b: ([], "R", [[1, 0], D(0), [1], mulw([1, 1], m), [0]], [], "J", [[1, 1, 1, 1], D(m), [1]], None))
rule("defect1", lambda n, m, k, b: ([], "R", [[1, 0], D(1), [1], mulw([1, 1], m), [0]], [], "L", [D(0), D(0), D(1 + m), [1]], None))
rule("defect2", lambda n, m, k, b: ([], "R", [[1, 0], D(2 + n), [1], mulw([1, 1], m), [0]], [S(0), S(0), mulw([1, 1], n), mulw([1, 0], 2 + m)], "R", [[1]], None))
rule("defect_blank0", lambda n, m, k, b: ([], "R", [[1, 0], D(0), [0, 0]], [S(0), [1, 0, 0, 1]], "R", [], None))
rule("defect_blankS", lambda n, m, k, b: ([], "R", [[1, 0], D(1 + n), [0, 0]], [S(0), S(0), [1], mulw([1, 1], n), [1, 0]], "R", [], None))
rule("paired", lambda n, m, k, b: ([], "R", [mulw([1, 0], 2 * k), D(n)], [S(0), mulw([1, 1, 0, 1], k), mulw([1, 0], n)], "R", [], None))
rule("emptyR", lambda n, m, k, b: ([], "R", [], [], "L", [D(0), D(0)], "rzero"))
rule("collide", lambda n, m, k, b: ([], "R", [[1, 0], D(0), D(0)], [], "J", [D(2), [1, 0]], None))
rule("pairR", lambda n, m, k, b: ([], "R", [[1, 0], D(2 + n), D(2 + n)], [PL(n)], "R", [[1, 0]], None))

# The engine's scan lemmas (scans.py), source frame:
# f(n) -> ((lpushX, stateX, onRight, rwordsX), (lpushY, stateY, onRight, rwordsY))
# (no mode prefix: rwords is the whole known right part).
SCANS = {
  "scanR": lambda n: (([], "A", True, [[0, 1], mulw([1, 1], n)]), ([mulw([1, 0], n)], "A", True, [[0, 1]])),
  "scanB": lambda n: (([mulw([0, 1], n)], "B", False, []), ([], "B", False, [mulw([1, 1], n)])),
  "scanC": lambda n: (([mulw([1, 0], n)], "C", False, []), ([], "C", False, [mulw([1, 1], n)])),
  "scanPair": lambda n: (([], "A", True, [[0, 1], mulw([0, 1, 0, 1], n)]), ([mulw([1, 1, 0, 1], n)], "A", True, [[0, 1]])),
  "ones": lambda n: (([], "A", True, [mulw([1], n)]), ([mulw([1], n)], "A", True, [])),
  "ones2_1": lambda n: (([], "A", True, [[1], mulw([1, 1], n)]), ([mulw([1, 1], n)], "A", True, [[1]])),
}


# --------------------------------------------------------------------------
# Source-frame statement -> open-machine configuration
# --------------------------------------------------------------------------


def reverse_items(items):
  """Tape-order items -> near-first items on the left half (reversed)."""
  out = []
  for x in reversed(items):
    out.append(run(tuple(reversed(x[1])), x[2]) if is_run(x) else x)
  return out


def open_config(lpush, state, on_right, rwords, lend, rend):
  # left half near-first: the last pushed word nearest, each word's first cell nearest
  left = []
  for w in lpush:
    left = as_items(w) + left
  right = [1]  # the open machine's extra cell
  for w in rwords:
    right += as_items(w)
  return Config([left, right], [lend, rend], QMAP[state], RIGHT if on_right else LEFT)


def rule_configs(name, args):
  lX, mX, rX, lY, mY, rY, ov = RULES[name](*args)
  lend = ZERO if ov == "zero" else REST
  rend = ZERO if ov == "rzero" else REST
  qx, onx, px = MODE[mX]
  qy, ony, py = MODE[mY]
  X = open_config(lX, qx, onx, [px] + list(rX), lend, rend)
  Y = open_config(lY, qy, ony, [py] + list(rY), lend, rend)
  return X, Y


def scan_configs(name, args):
  (lx, qx, ox, rx), (ly, qy, oy, ry) = SCANS[name](args[0])
  return (open_config(lx, qx, ox, rx, REST, REST), open_config(ly, qy, oy, ry, REST, REST))


def sym_args(k_shift=True):
  n, m, k, b = (Cnt(var(PARAMS[p])) for p in "nmkb")
  # k ranges over k >= 1: k = k' + 1 with k' a natural
  return n, m, k + 1, b


# --------------------------------------------------------------------------
# Cross-check against the engine's own files
# --------------------------------------------------------------------------


def config_tape(cfg, vals, base_l, base_r):
  """Concrete tape (list, head index, state) of an open-machine config."""
  sigma = {PARAMS[p]: v for p, v in vals.items()}
  sigma[PARAMS["k"]] = vals["k"] - 1
  L = expand_half(cfg.halves[LEFT], sigma) + base_l
  R = expand_half(cfg.halves[RIGHT], sigma) + base_r
  return L, R, cfg.q, cfg.d


def cross_check(engine_dir, trials=40, seed=7):
  sys.path.insert(0, engine_dir)
  import rules as er  # noqa: E402  (the engine's file, data only)

  rnd = random.Random(seed)
  CAN = {"R": ("E", 1, 0, 0), "L": ("B", 1, 1, 0), "J": ("C", 1, 1, 0)}
  bad = []
  for name in RULES:
    for _ in range(trials):
      vals = {"n": rnd.randint(0, 5), "m": rnd.randint(0, 5), "k": rnd.randint(1, 5), "b": rnd.randint(0, 5)}
      args = (vals["n"], vals["m"], vals["k"], vals["b"])
      X, Y = rule_configs(name, sym_args())
      lX, mX, rX, lY, mY, rY, ov = er.RULES[name](*args)
      lb = [rnd.randint(0, 1) for _ in range(30)]
      rb = [rnd.randint(0, 1) for _ in range(30)]
      if ov == "zero":
        lb = [0] * 30
      if ov == "rzero":
        rb = [0] * 30
      er.ANCHOR_L[0] = ov == "rzero"
      for mine, (lp, md, rw) in ((X, (lX, mX, rX)), (Y, (lY, mY, rY))):
        t, h, q = er.Oopt(*er.mat(lb, lp, md, rw, rb)[:2], CAN[md])
        if not same(mine, vals, lb, rb, t, h, q):
          bad.append((name, vals))
  # scans.py runs its own search at import time: load only its definitions
  import os, types

  src = open(os.path.join(engine_dir, "scans.py")).read()
  es = types.ModuleType("scans_defs")
  es.__dict__.update(er.__dict__)
  exec(src[: src.index("random.seed(")].replace("from rules import *", ""), es.__dict__)

  for name in SCANS:
    for _ in range(trials):
      n = rnd.randint(0, 8)
      vals = {"n": n, "m": 0, "k": 1, "b": 0}
      X, Y = scan_configs(name, sym_args())
      lb = [rnd.randint(0, 1) for _ in range(30)]
      rb = [rnd.randint(0, 1) for _ in range(30)]
      (lx, qx, ox, rx), (ly, qy, oy, ry) = es.SC[name](n)
      for mine, (lp, qq, on, rw) in ((X, (lx, qx, ox, rx)), (Y, (ly, qy, oy, ry))):
        opt = {"A": ("E", 1, 0, 0), "B": ("B", 1, 1, 0), "C": ("C", 1, 1, 0)}[qq]
        tt, hh, _ = es.cfg(lb, lp, qq, on, rw, rb)
        t, h, q = er.Oopt(tt, hh, opt)
        if not same(mine, vals, lb, rb, t, h, q):
          bad.append((name, vals))
  return bad


def same(cfg, vals, lb, rb, t, h, q):
  L, R, qq, d = config_tape(cfg, vals, lb, rb)
  if "ABCDEF"[qq] != q:
    return False
  if d == RIGHT:
    left_cells = [t[h - 1 - i] for i in range(len(L))]
    right_cells = [t[h + i] for i in range(len(R))]
  else:
    left_cells = [t[h - i] for i in range(len(L))]
    right_cells = [t[h + 1 + i] for i in range(len(R))]
  return left_cells == L and right_cells == R


def simulate_check(kind, name, steps_of, trials=20, seed=11):
  """Direct simulation: from X with random far parts, the configuration after
  exactly the proved number of steps must be Y. steps_of(vals) gives the
  proved step count. Returns a list of failures."""
  from kernel import parse_tm

  tm = parse_tm(OPEN)[0]
  rnd = random.Random(seed)
  build = rule_configs if kind == "rule" else scan_configs
  X, Y = build(name, sym_args())
  bad = []
  for _ in range(trials):
    vals = {"n": rnd.randint(0, 6), "m": rnd.randint(0, 6), "k": rnd.randint(1, 6), "b": rnd.randint(0, 6)}
    lb = [rnd.randint(0, 1) for _ in range(40)] if X.ends[LEFT] == REST else [0] * 40
    rb = [rnd.randint(0, 1) for _ in range(40)] if X.ends[RIGHT] == REST else [0] * 40
    L, R, q, d = config_tape(X, vals, lb, rb)
    LY, RY, qy, dy = config_tape(Y, vals, lb, rb)
    # pad the blank end so that the tapes line up on the other (REST) side
    pad = 8
    tx, ty = len(L) + len(R), len(LY) + len(RY)
    if X.ends[LEFT] == ZERO:
      L, LY = L + [0] * (pad + max(0, ty - tx)), LY + [0] * (pad + max(0, tx - ty))
    elif X.ends[RIGHT] == ZERO:
      R, RY = R + [0] * (pad + max(0, ty - tx)), RY + [0] * (pad + max(0, tx - ty))
    if len(L) + len(R) != len(LY) + len(RY):
      bad.append((vals, "sizes differ"))
      continue
    tape = L[::-1] + R
    h = len(L) if d == RIGHT else len(L) - 1
    target = LY[::-1] + RY
    hy = len(LY) if dy == RIGHT else len(LY) - 1
    n = steps_of(vals)
    for _ in range(n):
      if not 0 <= h < len(tape):
        break
      tr = tm[(q, tape[h])]
      if tr is None:
        break
      tape[h] = tr[0]
      h += 1 if tr[1] == RIGHT else -1
      q = tr[2]
    if (tape, h, q) != (target, hy, qy):
      bad.append((vals, n))
  return bad


def steps_function(res, used):
  """vals -> step count, from the proof's case tree."""
  leaves = []
  for lf in res.leaves:
    conds = {}
    inv = {}
    for p in "nmkb":
      e, shift = lf.case[p], (1 if p == "k" else 0)
      if type(e) is int:
        conds[p] = ("eq", e + shift)
      else:
        (v,) = e.variables()
        c = int(e.const())
        conds[p] = ("ge", c + shift)
        inv[v] = (p, c + shift)
    leaves.append((conds, inv, lf.steps))

  def f(vals):
    for conds, inv, st in leaves:
      if all((vals[p] == x) if op == "eq" else (vals[p] >= x) for p, (op, x) in conds.items()):
        sig = {v: vals[p] - c for v, (p, c) in inv.items()}
        r = st if type(st) is int else subst(st, sig)
        return int(r)
    raise ValueError(f"no case covers {vals}")

  return f


# --------------------------------------------------------------------------


def leaf_view(case, steps, used):
  """Describe a proof case in the original parameters: returns (text, steps)
  with steps rewritten in the original parameter names."""
  parts, inv = [], {}
  for p in "nmkb":
    e = case[p]
    shift = 1 if p == "k" else 0  # k = k' + 1
    if type(e) is int:
      if p in used:
        parts.append(f"{p}={e + shift}")
      continue
    vs = e.variables()
    c = int(e.const())
    (v,) = vs
    inv[v] = add(var(PARAMS[p]), -(c + shift))
    if c > 0 and p in used:
      parts.append(f"{p}>={c + shift}")
  st = steps if type(steps) is int else norm(subst(steps, inv))
  return ", ".join(parts) or "all", st


def fmt(e):
  if type(e) is int:
    return str(e)
  names = {v: p for p, v in PARAMS.items()}
  terms = []
  for mono, c in sorted(e.t.items(), key=lambda kv: (-len(kv[0]), kv[0])):
    s = "*".join(names[v] + (f"^{p}" if p > 1 else "") for v, p in mono)
    c = int(c) if c.denominator == 1 else c
    terms.append((f"{c}" if not s else (s if c == 1 else f"{c}*{s}")))
  return " + ".join(terms)


def main(argv=None):
  ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
  ap.add_argument("--against", help="directory with the engine's rules.py and scans.py")
  ap.add_argument("--json", help="write results here")
  ap.add_argument("--sim", type=int, default=20, help="random direct-simulation checks per rule (0: none)")
  a = ap.parse_args(argv)
  if a.against:
    bad = cross_check(a.against)
    print(f"cross-check against {a.against}: {'OK' if not bad else bad[:5]}")
    if bad:
      return 1
  prover = Prover(OPEN)
  out = {}
  allok = True
  params = {p: PARAMS[p] for p in "nmkb"}
  for kind, table, build in (("rule", RULES, rule_configs), ("scan", SCANS, scan_configs)):
    for name in table:
      X, Y = build(name, sym_args())
      res = prove_rule(prover, X, Y, params)
      allok &= res.ok
      used = sorted({p for p in "nmkb" if any(PARAMS[p] in (it[2].variables() if is_run(it) and isinstance(it[2], Poly) else set()) for h in X.halves + Y.halves for it in h)})
      if res.ok:
        cases = []
        for lf in res.leaves:
          c, st = leaf_view(lf.case, lf.steps, used)
          cases.append((c, fmt(st)))
        sim = ""
        if a.sim:
          bad = simulate_check(kind, name, steps_function(res, used), trials=a.sim)
          sim = f"  (direct simulation: {a.sim - len(bad)}/{a.sim} agree)"
          allok &= not bad
        print(f"{kind} {name:14s} PROVED  " + "; ".join(f"[{c}] {s} steps" for c, s in cases) + sim)
        out[name] = {"kind": kind, "proved": True, "cases": [{"case": c, "steps": s} for c, s in cases]}
      else:
        print(f"{kind} {name:14s} FAILED  {res.error}")
        out[name] = {"kind": kind, "proved": False, "error": res.error}
  if a.json:
    with open(a.json, "w") as f:
      json.dump(out, f, indent=1)
  return 0 if allok else 2


if __name__ == "__main__":
  sys.exit(main())
