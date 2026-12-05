"""Symbolic prover for tape rules over runs of whole words.

A rule states that a configuration X reaches a configuration Y, where both are
written with runs `w^c` of words w of any length, the counts c are polynomials
in parameters that range over the naturals, and the far ends of the tape are
either arbitrary (REST: the rule holds whatever is there) or all blank (ZERO).

The prover simulates the base machine on X symbolically and stops when the
configuration equals Y (checked on a normal form). It uses only:

* single base steps on known cells;
* a chain lemma: if `q> P u` reaches `u' q> P` without the head leaving the
  window P+u (P a short literal context carried along, possibly empty), then
  `q> P u^c` reaches `u'^c q> P` in c times as many steps, for every c >= 0
  (and the same facing left);
* case splits: when a run whose count may be 0 must be opened, the proof
  splits on a parameter v of that count into v = 0 and v = v + 1, and both
  cases must be proved.

A proof fails if the head reads an unknown (REST) cell, the machine halts, the
step budget runs out, or the split depth is exceeded. The result for a proved
rule is a case tree with an exact step count (a polynomial) in every leaf.

This file depends only on the polynomial helpers of kernel.py (no Quick_Sim
code) and on the base machine table.
"""

from __future__ import annotations

from dataclasses import dataclass, field

from kernel import LEFT, RIGHT, Poly, add, mul, norm, parse_tm, provably_ge, sub, subst, var

REST = "REST"
ZERO = "ZERO"


class ProofFail(Exception):
  pass


# --------------------------------------------------------------------------
# Counts
# --------------------------------------------------------------------------


def is_const(c):
  return type(c) is int


def ge1(c):
  return provably_ge(c, 1)


def divide(c, j):
  """c / j if it is a count with integer coefficients, else None."""
  if j == 1:
    return c
  if is_const(c):
    return c // j if c % j == 0 else None
  t = {m: v / j for m, v in c.t.items()}
  if any(v.denominator != 1 for v in t.values()):
    return None
  return norm(Poly(t))


def pick_split_var(c):
  """A variable of count c to split on (c is not provably >= 1)."""
  if isinstance(c, Poly):
    vs = sorted(c.variables())
    if vs:
      return vs[0]
  raise ProofFail(f"cannot split count {c!r}")


# --------------------------------------------------------------------------
# Halves: lists near-head first of items, each an int cell (0/1) or a run
# ("run", word, count) with the word written near-head first.
# --------------------------------------------------------------------------


def run(word, c):
  return ("run", tuple(word), c)


def is_run(x):
  return type(x) is tuple


def subst_half(items, sigma):
  out = []
  for x in items:
    if is_run(x):
      out.append(run(x[1], norm(subst(x[2], sigma)) if not is_const(x[2]) else x[2]))
    else:
      out.append(x)
  return out


def primitive_root(w):
  n = len(w)
  for p in range(1, n + 1):
    if n % p == 0 and w[:p] * (n // p) == w:
      return w[:p], n // p
  return w, 1


def normal_half(items, end):
  """Normal form of a half (sound: every rewrite is an identity of tapes)."""
  # 1. expand constant runs, reduce words to primitive roots
  xs = []
  for x in items:
    if is_run(x):
      w, c = x[1], x[2]
      r, j = primitive_root(w)
      c = mul(c, j)
      if is_const(c):
        xs.extend(list(r) * c)
      else:
        xs.append(run(r, c))
    else:
      xs.append(x)
  # 2. rewrite to a fixpoint
  changed = True
  while changed:
    changed = False
    i = 0
    while i < len(xs):
      x = xs[i]
      if is_run(x):
        w, c = x[1], x[2]
        L = len(w)
        # merge with an equal run behind (far side)
        if i + 1 < len(xs) and is_run(xs[i + 1]) and xs[i + 1][1] == w:
          xs[i : i + 2] = [run(w, add(c, xs[i + 1][2]))]
          changed = True
          continue
        # absorb a full copy of w on the near side
        if i >= L and all(not is_run(y) for y in xs[i - L : i]) and tuple(xs[i - L : i]) == w:
          xs[i - L : i + 1] = [run(w, add(c, 1))]
          i -= L
          changed = True
          continue
        # absorb a full copy on the far side
        if i + L < len(xs) + 0 and all(not is_run(y) for y in xs[i + 1 : i + 1 + L]) and tuple(xs[i + 1 : i + 1 + L]) == w:
          xs[i : i + 1 + L] = [run(w, add(c, 1))]
          changed = True
          continue
        # rotate: w^c x with x == w[0]  ->  x (w[1:] w[0])^c
        if i + 1 < len(xs) and not is_run(xs[i + 1]) and xs[i + 1] == w[0]:
          xs[i : i + 2] = [w[0], run(w[1:] + w[:1], c)]
          changed = True
          continue
        # rotate past the first cell of a nonempty run behind:
        # w^c v^e (e >= 1, v[0] == w[0])  ->  w[0] (w[1:] w[0])^c v[1:] v^(e-1)
        if i + 1 < len(xs) and is_run(xs[i + 1]) and xs[i + 1][1][0] == w[0] and ge1(xs[i + 1][2]):
          v, e = xs[i + 1][1], xs[i + 1][2]
          xs[i : i + 2] = [w[0], run(w[1:] + w[:1], c)] + list(v[1:]) + [run(v, sub(e, 1))]
          changed = True
          continue
      i += 1
  # 3. blanks next to the blank end
  if end == ZERO:
    while xs and ((not is_run(xs[-1]) and xs[-1] == 0) or (is_run(xs[-1]) and set(xs[-1][1]) == {0})):
      xs.pop()
  return tuple(xs), end


# --------------------------------------------------------------------------
# Configurations
# --------------------------------------------------------------------------


@dataclass
class Config:
  halves: list  # [left items, right items]
  ends: list  # [left end, right end]
  q: int
  d: int  # the head reads halves[d][0]

  def copy(self):
    return Config([list(self.halves[0]), list(self.halves[1])], list(self.ends), self.q, self.d)

  def subst(self, sigma):
    return Config([subst_half(h, sigma) for h in self.halves], list(self.ends), self.q, self.d)

  def normal(self):
    """Normal form; the head is put facing right when the cell under it is known."""
    c = self.copy()
    if c.d == LEFT:
      cell = peek_cell(c, LEFT)
      if cell is not None:
        pop_cell(c, LEFT)
        c.halves[RIGHT].insert(0, cell)
        c.d = RIGHT
    nl = normal_half(c.halves[LEFT], c.ends[LEFT])
    nr = normal_half(c.halves[RIGHT], c.ends[RIGHT])
    return (c.q, c.d, nl, nr)


def peek_cell(c, side):
  """The known cell at the front of a half, or None (unknown or needs a split)."""
  h = c.halves[side]
  while h:
    x = h[0]
    if not is_run(x):
      return x
    if is_const(x[2]) and x[2] == 0:
      h.pop(0)
      continue
    if ge1(x[2]):
      return x[1][0]
    return None
  return 0 if c.ends[side] == ZERO else None


def pop_cell(c, side):
  h = c.halves[side]
  x = h[0] if h else None
  if x is None:
    return 0  # ZERO end
  if not is_run(x):
    h.pop(0)
    return x
  w, cnt = x[1], x[2]
  h[0:1] = list(w[1:]) + ([run(w, sub(cnt, 1))] if not (is_const(cnt) and cnt == 1) else [])
  return w[0]


# --------------------------------------------------------------------------
# Prover
# --------------------------------------------------------------------------


@dataclass
class Leaf:
  case: dict
  steps: object
  moves: int


@dataclass
class Result:
  ok: bool
  leaves: list = field(default_factory=list)
  error: str = ""


class Prover:
  def __init__(self, tm_text, max_moves=20000, max_depth=6, max_ctx=12, chain_steps=100000, max_mult=4):
    self.tm, self.nstates, _ = parse_tm(tm_text)
    self.max_moves = max_moves
    self.max_depth = max_depth
    self.max_ctx = max_ctx
    self.chain_steps = chain_steps
    self.max_mult = max_mult

  # -- chain lemma -------------------------------------------------------
  def try_chain(self, c):
    """Facing d, front = P (literal cells) + run(u, n) + ...; try the chain
    lemma with context P over u^j (j = 1..max_mult, when j divides n).
    On success, rewrite c and return the number of steps (a count)."""
    d = c.d
    front = c.halves[d]
    i = 0
    while i < len(front) and not is_run(front[i]):
      i += 1
    if i >= len(front) or i > self.max_ctx:
      return None
    P = list(front[:i])
    u0, n0 = front[i][1], front[i][2]
    for j in range(1, self.max_mult + 1):
      n = divide(n0, j)
      if n is None:
        continue
      u = u0 * j
      r = self.cross(P, u, c.q, d)
      if r is None:
        continue
      uprime, t = r
      del front[: i + 1]
      front[0:0] = P
      # u'^n now lies behind the head; the nearest cell is the last of u'
      c.halves[1 - d].insert(0, run(tuple(reversed(uprime)), n))
      return mul(n, t)
    return None

  def cross(self, P, u, q0, d):
    """Run q0 on the window P+u (head on its first cell, facing d) until the
    head is on cell len(u) in state q0 with the window ending in P. Returns
    (u', steps) or None if the head leaves the window, the machine halts or
    loops, or the step budget runs out."""
    win = P + list(u)
    pos, q, t = 0, q0, 0
    L = len(u)
    seen = set()
    while 0 <= pos < len(win):
      if pos == L and q == q0 and t > 0 and win[L:] == P:
        return win[:L], t
      key = (pos, q, tuple(win))
      if key in seen or t > self.chain_steps:
        return None
      seen.add(key)
      tr = self.tm[(q, win[pos])]
      if tr is None:
        return None
      w, mv, q2 = tr
      win[pos] = w
      pos += 1 if mv == d else -1
      q = q2
      t += 1
    return None

  # -- one move ----------------------------------------------------------
  def move(self, c):
    """Advance c by one move. Returns steps taken, or ("split", var)."""
    steps = self.try_chain(c)
    if steps is not None:
      return steps
    d = c.d
    front = c.halves[d]
    # drop empty runs
    while front and is_run(front[0]) and is_const(front[0][2]) and front[0][2] == 0:
      front.pop(0)
    if not front:
      if c.ends[d] != ZERO:
        raise ProofFail("the head reads an unknown cell (rest of the tape)")
      sym = 0
    else:
      x = front[0]
      if is_run(x):
        if not ge1(x[2]):
          return ("split", pick_split_var(x[2]))
      sym = pop_cell(c, d)
    tr = self.tm[(c.q, sym)]
    if tr is None:
      raise ProofFail("the machine halts")
    w, mv, q2 = tr
    if mv == d:
      c.halves[1 - d].insert(0, w)
    else:
      c.halves[d].insert(0, w)
      c.d = mv
    c.q = q2
    return 1

  # -- proof -------------------------------------------------------------
  def prove(self, X, Y, case=None, depth=0):
    case = dict(case or {})
    c = X.copy()
    target = Y.normal()
    steps = 0
    for moves in range(self.max_moves + 1):
      if c.normal() == target:
        return Result(True, [Leaf(case, steps, moves)])
      if moves == self.max_moves:
        break
      r = self.move(c)
      if type(r) is tuple and r[0] == "split":
        v = r[1]
        if depth >= self.max_depth:
          raise ProofFail(f"split depth {self.max_depth} exceeded")
        leaves = []
        for val in (0, add(var(v), 1)):
          sigma = {v: val}
          res = self.prove(c.subst(sigma), Y.subst(sigma), _compose(case, v, val), depth + 1)
          for lf in res.leaves:
            lf.steps = add(norm(subst(steps, sigma)) if not is_const(steps) else steps, lf.steps)
          leaves.extend(res.leaves)
        return Result(True, leaves)
      steps = add(steps, r)
    raise ProofFail(f"target not reached within {self.max_moves} moves")


def _compose(case, v, val):
  """case maps parameter name -> expression in proof variables; apply v := val."""
  out = {}
  for k, e in case.items():
    out[k] = e if is_const(e) else norm(subst(e, {v: val}))
  return out


def prove_rule(prover, X, Y, params):
  """params: dict name -> var id. Returns Result (never raises)."""
  case = {name: var(v) for name, v in params.items()}
  try:
    return prover.prove(X, Y, case)
  except ProofFail as e:
    return Result(False, [], str(e))


def expand_half(items, sigma, extra=0):
  """Concrete cells of a half at parameter values sigma (var id -> int)."""
  out = []
  for x in items:
    if is_run(x):
      c = x[2] if is_const(x[2]) else subst(x[2], sigma)
      if not is_const(c) or c < 0:
        raise ValueError(f"count {c} not a natural at {sigma}")
      out.extend(list(x[1]) * c)
    else:
      out.append(x)
  return out
