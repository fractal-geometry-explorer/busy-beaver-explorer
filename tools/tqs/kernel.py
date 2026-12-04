"""Independent checker ("kernel") for runs of Ligocki's Quick_Sim.

This file does not import any Quick_Sim code. It knows only the base Turing
machine and a small run-length tape model, and it re-checks every move that
Quick_Sim claims:

* a macro move:  run the base machine for the claimed number of steps;
* a chain move:  one crossing of the block (with the block behind the head, in
  back-symbol mode) is simulated, and must come out on the far side in the same
  state with the block behind unchanged; c crossings then follow by induction;
* a rule move:   the rule must have been verified (below); the kernel matches
  the configuration against the rule's start shape, checks that every one of
  the k applications starts above the rule's minimums, computes the result and
  the exact step count (a sum of the rule's step polynomial, closed form);
* a rule:        Quick_Sim's own proof trace (the configurations of its
  symbolic simulation) is replayed: each step is checked as above with the
  counts as linear expressions in variables that range over all naturals, the
  first configuration must be the rule's start shape, the last one the start
  shape shifted by the rule's diffs, and the summed steps must equal the rule's
  step polynomial.

Configurations are compared on a canonical form (whole blocks, adjacent equal
blocks merged, empty runs dropped, blank blocks absorbed into the infinite
blank end), so the kernel does not depend on how Quick_Sim chunks the tape.

Counts are Python ints (concrete), INF (the blank end), or Poly (a polynomial
with rational coefficients in variables that are >= 0).
"""

from __future__ import annotations

from fractions import Fraction
from functools import lru_cache

LEFT, RIGHT = 0, 1
KERNEL_VERSION = "tqs-kernel 1"


class KernelError(Exception):
  """A claimed move could not be verified."""


# --------------------------------------------------------------------------
# Polynomials over naturals-valued variables
# --------------------------------------------------------------------------


class _Inf:
  __slots__ = ()

  def __repr__(self):
    return "INF"


INF = _Inf()


class Poly:
  """Immutable polynomial: dict monomial -> Fraction. A monomial is a sorted
  tuple of (var_id, power); () is the constant term."""

  __slots__ = ("t", "_h")

  def __init__(self, terms):
    self.t = {m: c for m, c in terms.items() if c != 0}
    self._h = None

  def __eq__(self, other):
    return isinstance(other, Poly) and self.t == other.t

  def __hash__(self):
    if self._h is None:
      self._h = hash(frozenset(self.t.items()))
    return self._h

  def __repr__(self):
    if not self.t:
      return "0"
    parts = []
    for m, c in sorted(self.t.items()):
      mono = "*".join(f"x{v}" + (f"^{p}" if p != 1 else "") for v, p in m)
      parts.append(f"{c}" + (f"*{mono}" if mono else ""))
    return " + ".join(parts)

  def const(self):
    return self.t.get((), Fraction(0))

  def degree(self):
    return max((sum(p for _, p in m) for m in self.t), default=0)

  def variables(self):
    return {v for m in self.t for v, _ in m}


def var(v):
  return Poly({((v, 1),): Fraction(1)})


def _as_poly(a):
  if isinstance(a, Poly):
    return a
  if isinstance(a, (int, Fraction)):
    return Poly({(): Fraction(a)})
  raise KernelError(f"not a finite count: {a!r}")


def norm(a):
  """Return an int if `a` is a constant integer, else the Poly."""
  if isinstance(a, Poly):
    if not a.t:
      return 0
    if len(a.t) == 1 and () in a.t:
      c = a.t[()]
      if c.denominator == 1:
        return int(c)
    return a
  if isinstance(a, Fraction):
    if a.denominator == 1:
      return int(a)
    return Poly({(): a})
  return a


def add(a, b):
  if a is INF or b is INF:
    return INF
  if type(a) is int and type(b) is int:
    return a + b
  pa, pb = _as_poly(a), _as_poly(b)
  t = dict(pa.t)
  for m, c in pb.t.items():
    t[m] = t.get(m, 0) + c
  return norm(Poly(t))


def neg(a):
  if type(a) is int:
    return -a
  return norm(Poly({m: -c for m, c in _as_poly(a).t.items()}))


def sub(a, b):
  return add(a, neg(b))


def _mono_mul(m1, m2):
  d = dict(m1)
  for v, p in m2:
    d[v] = d.get(v, 0) + p
  return tuple(sorted(d.items()))


def mul(a, b):
  if a is INF or b is INF:
    raise KernelError("multiplication by INF")
  if type(a) is int and type(b) is int:
    return a * b
  pa, pb = _as_poly(a), _as_poly(b)
  t = {}
  for m1, c1 in pa.t.items():
    for m2, c2 in pb.t.items():
      m = _mono_mul(m1, m2)
      t[m] = t.get(m, 0) + c1 * c2
  return norm(Poly(t))


def power(a, n):
  r = 1
  for _ in range(n):
    r = mul(r, a)
  return r


def subst(a, sigma):
  """Substitute variables: sigma maps var_id -> count (int or Poly)."""
  if type(a) is int or a is INF:
    return a
  if isinstance(a, Fraction):
    return norm(a)
  out = 0
  for m, c in a.t.items():
    term = Fraction(c)
    term = norm(term)
    for v, p in m:
      term = mul(term, power(sigma[v], p) if v in sigma else power(var(v), p))
    out = add(out, term)
  return out


def is_zero(a):
  return type(a) is int and a == 0 or (isinstance(a, Poly) and not a.t)


def provably_ge(a, c):
  """True if a >= c for every assignment of naturals to the variables.
  Sufficient test: every non-constant coefficient >= 0 and const >= c."""
  if a is INF:
    return True
  if type(a) is int:
    return a >= c
  p = _as_poly(a)
  for m, coef in p.t.items():
    if m != () and coef < 0:
      return False
  return p.const() >= c


def is_linear(a):
  return type(a) is int or (isinstance(a, Poly) and a.degree() <= 1)


# Power sums: S_p(n) = sum_{j=0}^{n-1} j^p as a polynomial in n (Fraction coeffs).
@lru_cache(maxsize=None)
def _power_sum_coeffs(p):
  # Use sum_{j<n} j^p, via the recurrence from (j+1)^{p+1} - j^{p+1}.
  # n^{p+1} = sum_{i=0}^{p} C(p+1, i) S_i(n)  =>  S_p = (n^{p+1} - sum_{i<p} C(p+1,i) S_i) / (p+1)
  from math import comb

  coeffs = [Fraction(0)] * (p + 2)
  coeffs[p + 1] = Fraction(1)
  for i in range(p):
    ci = _power_sum_coeffs(i)
    for d, c in enumerate(ci):
      coeffs[d] -= comb(p + 1, i) * c
  return tuple(c / (p + 1) for c in coeffs)


_J = -1  # a private variable id used as the summation index


def series_sum(expr, n):
  """sum_{j=0}^{n-1} expr(j), where expr is a polynomial in the variable _J and
  n is a count (int or Poly) >= 0."""
  p = _as_poly(expr)
  # group by power of _J
  by_pow = {}
  for m, c in p.t.items():
    jp = 0
    rest = []
    for v, e in m:
      if v == _J:
        jp = e
      else:
        rest.append((v, e))
    by_pow.setdefault(jp, {})
    key = tuple(rest)
    by_pow[jp][key] = by_pow[jp].get(key, 0) + c
  total = 0
  for jp, t in by_pow.items():
    coef = norm(Poly(t))
    sp = 0
    for d, c in enumerate(_power_sum_coeffs(jp)):
      if c:
        sp = add(sp, mul(norm(c), power(n, d)))
    total = add(total, mul(coef, sp))
  return total


# --------------------------------------------------------------------------
# Machines
# --------------------------------------------------------------------------


def parse_tm(text):
  """Standard text format, e.g. 1RB1LC_1RC1RB_1RD0LE_1LA1LD_---0LA.
  Returns dict (state, symbol) -> (write, move, next_state) or None (halt)."""
  rows = text.strip().split("_")
  nsym = len(rows[0]) // 3
  tm = {}
  for q, row in enumerate(rows):
    if len(row) != 3 * nsym:
      raise ValueError(f"bad row {row!r}")
    for s in range(nsym):
      cell = row[3 * s : 3 * s + 3]
      if cell[2] in "-Z" or cell == "---" or (ord(cell[2]) - ord("A")) >= len(rows):
        tm[(q, s)] = None
      else:
        w = int(cell[0])
        mv = {"L": LEFT, "R": RIGHT}[cell[1]]
        tm[(q, s)] = (w, mv, ord(cell[2]) - ord("A"))
  return tm, len(rows), nsym


# --------------------------------------------------------------------------
# Configurations
# --------------------------------------------------------------------------

REST = "REST"  # block marker: the unknown rest of the tape (limited rules)


def is_count(c):
  """A natural number for every assignment: an int >= 0, INF, or a Poly with
  integer coefficients that is provably >= 0."""
  if c is INF:
    return True
  if type(c) is int:
    return c >= 0
  if isinstance(c, Poly):
    return all(v.denominator == 1 for v in c.t.values()) and provably_ge(c, 0)
  return False


def push_run(half, b, c):
  """Push a run on top of a half, keeping the half canonical: empty runs are
  dropped and a run of the same block as the top one is merged into it (so a
  blank block next to the infinite blank end is absorbed)."""
  if b != REST and not is_count(c):
    raise KernelError(f"run count {c} is not provably a natural number")
  if c is not INF and is_zero(c):
    return
  if half and half[-1][0] == b and b != REST:
    half[-1] = (b, add(half[-1][1], c))
  else:
    half.append((b, c))


def canon_half(runs, k=None):
  out = []
  for b, c in runs:
    if b != REST:
      if k is not None and len(b) != k:
        raise KernelError(f"block of size {len(b)} on a tape of block size {k}")
      if c is not INF and not provably_ge(c, 0):
        raise KernelError(f"count {c} may be negative")
    push_run(out, b, c)
  return out


class State:
  """A base-level configuration, mutated in place by the moves.

  halves[LEFT], halves[RIGHT]: lists of runs (block, count), far end first,
  nearest the head last, kept canonical (see push_run). Blocks are tuples of
  base symbols in left-to-right order, all of size k. The head sits between
  the halves and is about to read the nearest cell of halves[d], in base
  state q. Quick_Sim's back symbol is the top block of the half behind the head.
  """

  __slots__ = ("halves", "q", "d", "k", "halt_cells")

  def __init__(self, L, R, q, d, k):
    self.halves = [canon_half(L, k), canon_half(R, k)]
    self.q, self.d, self.k = q, d, k
    self.halt_cells = None

  def copy(self):
    s = State.__new__(State)
    s.halves = [list(self.halves[0]), list(self.halves[1])]
    s.q, s.d, s.k = self.q, self.d, self.k
    s.halt_cells = None
    return s

  def key(self):
    return (tuple(self.halves[0]), self.q, self.d, tuple(self.halves[1]))

  def __eq__(self, other):
    return isinstance(other, State) and self.key() == other.key()

  def __repr__(self):
    def fmt(runs):
      return " ".join("..." if b == REST else "".join(map(str, b)) + "^" + str(c) for b, c in runs)

    q = "ABCDEFGHIJKLMNOP"[self.q]
    head = f"<{q}" if self.d == LEFT else f"{q}>"
    return f"{fmt(self.halves[0])} {head} {fmt(list(reversed(self.halves[1])))}"

  def size(self):
    return len(self.halves[0]) + len(self.halves[1])

  # -- primitive: take one block from the top run of a half --------------------
  def pop_block(self, side):
    half = self.halves[side]
    if not half:
      raise KernelError("ran off the end of a finite tape")
    b, c = half[-1]
    if b == REST:
      raise KernelError("read beyond the rule's window")
    if c is INF:
      return b
    if not provably_ge(c, 1):
      raise KernelError(f"cannot take a block from a run of {c}")
    c2 = sub(c, 1)
    if is_zero(c2):
      half.pop()
    else:
      half[-1] = (b, c2)
    return b

  # -- macro move: n base steps ---------------------------------------------
  def macro(self, n, tm):
    """Run n base steps. Returns None, or the step at which the machine halts
    (the halting transition counted as a step; the state is then left as it
    was before that step)."""
    k = self.k
    cells = [[], []]  # literal cells next to the head, nearest last
    q, d = self.q, self.d
    for i in range(n):
      st = cells[d]
      if not st:
        b = self.pop_block(d)
        if d == LEFT:
          st.extend(b)
        else:
          st.extend(reversed(b))
      t = tm[(q, st[-1])]
      if t is None:
        self.halt_cells = cells[0] + cells[1]
        return i + 1
      st.pop()
      w, mv, q = t
      cells[LEFT if mv == RIGHT else RIGHT].append(w)
      d = mv
    lc, rc = cells
    if len(lc) % k or len(rc) % k:
      raise KernelError("head not on a block boundary after the macro move")
    for i in range(0, len(lc), k):
      push_run(self.halves[LEFT], tuple(lc[i : i + k]), 1)
    for i in range(0, len(rc), k):
      push_run(self.halves[RIGHT], tuple(reversed(rc[i : i + k])), 1)
    self.q, self.d = q, d
    return None

  def run_to_halt(self, max_steps, tm):
    """Run until the halting transition (at most max_steps). The state is left
    at the moment of the halt: the cells next to the head are in halt_cells."""
    h = self.macro(max_steps, tm)
    if h is None:
      raise KernelError(f"no halt within {max_steps} steps")
    return h

  # -- chain move -----------------------------------------------------------
  def chain(self, tm, kb):
    """Cross the whole run in front of the head; kb = size of the back block
    (0 without back symbol). Returns the step count, or INF if the run is the
    infinite blank end (the machine then runs forever)."""
    d = self.d
    front, behind = self.halves[d], self.halves[1 - d]
    if not front:
      raise KernelError("no run in front of the head")
    w, c = front[-1]
    if w == REST:
      raise KernelError("chain into the unknown rest of the tape")
    # c = 0 is allowed: a chain over an empty run moves nothing (the crossing
    # lemma below is checked anyway, and B w^c -> s^c B holds for every c >= 0).
    if c is not INF and not provably_ge(c, 0):
      raise KernelError(f"chain over a run of {c}")
    B = ()
    if kb:
      if not behind or behind[-1][0] == REST:
        raise KernelError("no back block")
      B = behind[-1][0]
      if len(B) != kb:
        raise KernelError("back block of the wrong size")
    window = B + w if d == RIGHT else w + B
    pos = len(B) if d == RIGHT else len(w) - 1
    out, pos2, q2, d2, n1 = _cross(window, pos, self.q, tm)
    far = len(window) if d == RIGHT else -1
    if pos2 != far or q2 != self.q or d2 != d:
      raise KernelError("chain block is not crossed in the same state and direction")
    if d == RIGHT:
      s, B2 = tuple(out[: len(w)]), tuple(out[len(w) :])
    else:
      B2, s = tuple(out[: len(B)]), tuple(out[len(B) :])
    if B2 != B:
      raise KernelError("back block changed by the chain crossing")
    if c is INF:
      return INF
    front.pop()
    if kb:
      self.pop_block(1 - d)
    push_run(behind, s, c)
    if kb:
      push_run(behind, B, 1)
    return mul(c, n1)

  def window_loops(self, tm, kb, limit=10**6):
    """True if the macro move from here never leaves its window (front block
    plus back block): a configuration inside the window repeats."""
    d = self.d
    front, behind = self.halves[d], self.halves[1 - d]
    w = front[-1][0]
    B = behind[-1][0] if kb else ()
    if w == REST or B == REST:
      return False
    window = B + w if d == RIGHT else w + B
    pos = len(B) if d == RIGHT else len(w) - 1
    q = self.q
    cells = list(window)
    seen = set()
    for _ in range(limit):
      key = (pos, q, tuple(cells))
      if key in seen:
        return True
      seen.add(key)
      t = tm[(q, cells[pos])]
      if t is None:
        return False
      cells[pos], mv, q = t
      pos += 1 if mv == RIGHT else -1
      if not 0 <= pos < len(cells):
        return False
    return False

  # -- rule move ------------------------------------------------------------
  def apply_rule(self, rule, reps, kb):
    """Apply a verified rule `reps` times (None = forever). Returns the step
    count, or INF for the infinite case."""
    if not rule.verified:
      raise KernelError(f"rule {rule.num} is not verified ({rule.error})")
    if (self.q, self.d) != (rule.q, rule.d):
      raise KernelError("rule state mismatch")
    work = [list(self.halves[0]), list(self.halves[1])]
    behind = 1 - self.d
    if kb:
      tmp = State.__new__(State)
      tmp.halves, tmp.q, tmp.d, tmp.k, tmp.halt_cells = work, self.q, self.d, self.k, None
      if tmp.pop_block(behind) != rule.back:
        raise KernelError("rule back symbol mismatch")
    elif rule.back is not None:
      raise KernelError("rule has a back symbol")
    assign = {}
    for side, runs in ((LEFT, rule.L), (RIGHT, rule.R)):
      _match_half(work[side], runs, rule.limited, assign)
    decreasing = rule.decreasing()
    if reps is None:
      if decreasing:
        raise KernelError("infinite application claimed but a run decreases")
      if not rule.positive:
        raise KernelError("infinite application of a rule that may take 0 steps")
      return INF
    if not provably_ge(reps, 1) or not is_count(reps):
      raise KernelError(f"rule applied {reps} times")
    last = sub(reps, 1)
    for x, dv in decreasing:
      if not provably_ge(add(assign[x], mul(last, dv)), 0):
        raise KernelError(f"rule {rule.num}: a run would go below its minimum")
    for side in (LEFT, RIGHT):
      for b, c in rule.start_runs(side, shift=reps, assign=assign):
        if c is not INF and not provably_ge(c, 0):
          raise KernelError("rule result has a negative count")
        push_run(work[side], b, c)
    if kb:
      push_run(work[behind], rule.back, 1)
    sig = {x: add(assign[x], mul(var(_J), rule.diff_of(x))) for x in assign}
    steps = series_sum(subst(rule.steps, sig), reps)
    self.halves = work
    return steps


def _cross(window, pos, q, tm):
  """Simulate on a finite window until the head leaves it."""
  w = list(window)
  steps = 0
  seen = set()
  limit = 4 * len(w) * 16
  while 0 <= pos < len(w):
    t = tm[(q, w[pos])]
    if t is None:
      raise KernelError("halts inside a chain block")
    if steps > limit:
      key = (pos, q, tuple(w))
      if key in seen:
        raise KernelError("loops inside a chain block")
      seen.add(key)
    w[pos], mv, q = t
    d = mv
    pos += 1 if mv == RIGHT else -1
    steps += 1
  return w, pos, q, d, steps


def _match_half(work, rule_runs, limited, assign):
  """Match the near end of `work` against the rule's start runs (far-first)
  and remove the matched runs. A rule run with a variable of minimum 0 may be
  absent. Fills assign[var] = count - min."""
  for b, s in reversed(rule_runs):
    top = work[-1] if work else None
    if top is not None and top[0] == b:
      c = top[1]
      if s[0] == "inf":
        if c is not INF:
          raise KernelError("rule needs the blank end")
      elif s[0] == "const":
        if c is INF or not is_zero(sub(c, s[1])):
          raise KernelError(f"rule constant {s[1]} vs {c}")
      else:
        if c is INF:
          raise KernelError("variable run is infinite")
        v = sub(c, s[2])
        if not provably_ge(v, 0):
          raise KernelError(f"run {c} below the rule minimum {s[2]}")
        _assign(assign, s[1], v)
      work.pop()
    elif s[0] == "var" and s[2] == 0:
      _assign(assign, s[1], 0)
    else:
      raise KernelError("rule shape mismatch")
  if not limited and work:
    raise KernelError("rule shape mismatch (tape longer than the rule)")


def _assign(assign, x, v):
  if x in assign and not is_zero(sub(assign[x], v)):
    raise KernelError("variable used twice with different values")
  assign[x] = v


# --------------------------------------------------------------------------
# Rules
# --------------------------------------------------------------------------


class Rule:
  """A Diff rule: for all naturals x, Start(x) reaches Start(x + diff) in
  steps(x) base steps. Start halves L, R are lists of (block, spec) far-first
  with spec = ("const", n) | ("var", id, min) | ("inf",); for a limited rule
  each half continues, beyond its listed runs, with any tape at all."""

  def __init__(self, num, L, R, q, back, d, dL, dR, steps, limited):
    self.num = num
    self.L, self.R = L, R
    self.q, self.back, self.d = q, back, d
    self.dL, self.dR = dL, dR
    self.steps = steps
    self.limited = limited
    self.verified = False
    self.error = None
    self.positive = False  # every application takes >= 1 step

  def diff_of(self, x):
    for runs, diffs in ((self.L, self.dL), (self.R, self.dR)):
      for (b, s), dv in zip(runs, diffs):
        if s[0] == "var" and s[1] == x:
          return dv
    return 0

  def decreasing(self):
    out = []
    for runs, diffs in ((self.L, self.dL), (self.R, self.dR)):
      for (b, s), dv in zip(runs, diffs):
        if s[0] == "var" and dv < 0:
          out.append((s[1], dv))
    return out

  def start_runs(self, side, shift=None, assign=None):
    runs, diffs = (self.L, self.dL) if side == LEFT else (self.R, self.dR)
    out = []
    for (b, s), dv in zip(runs, diffs):
      if s[0] == "inf":
        out.append((b, INF))
      elif s[0] == "const":
        out.append((b, s[1]))
      else:
        x = assign[s[1]] if assign is not None else var(s[1])
        cnt = add(x, s[2])
        if shift is not None and dv:
          cnt = add(cnt, mul(shift, dv))
        out.append((b, cnt))
    return out

  def start_state(self, k, shift=None):
    """The start shape (or the start shifted by `shift` applications)."""
    halves = []
    for side in (LEFT, RIGHT):
      h = [(REST, None)] if self.limited else []
      for b, c in self.start_runs(side, shift=shift):
        if c is not INF and not provably_ge(c, 0):
          raise KernelError("rule shape has a count that may be negative")
        push_run(h, b, c)
      halves.append(h)
    if self.back is not None:
      push_run(halves[1 - self.d], self.back, 1)
    s = State.__new__(State)
    s.halves, s.q, s.d, s.k, s.halt_cells = halves, self.q, self.d, k, None
    return s


class Checker:
  """The machine and the macro-machine shape; checks moves and rules."""

  def __init__(self, tm_text, k, back):
    self.tm, self.nstates, self.nsym = parse_tm(tm_text)
    self.k = k
    self.kb = k if back else 0

  def state(self, raw):
    """A raw Quick_Sim configuration (L, R, q, back, d) as a State."""
    L, R, q, back, d = raw
    L, R = list(L), list(R)
    if back is not None:
      (L if d == RIGHT else R).append((back, 1))
    return State(L, R, q, d, self.k)

  def blank(self, q=0, d=RIGHT):
    z = (0,) * self.k
    return State([(z, INF)], [(z, INF)], q, d, self.k)

  def move(self, st, kind, info):
    """Apply one claimed move to `st` in place; returns its step count, or
    ("HALT", n) or ("INF", reason)."""
    if kind == "macro":
      n = info
      if type(n) is not int or n < 1:
        raise KernelError(f"macro move of {n} steps")
      h = st.macro(n, self.tm)
      if h is not None:
        raise KernelError(f"machine halts at step {h} of a {n}-step macro move")
      return n
    if kind == "chain":
      s = st.chain(self.tm, self.kb)
      if s is INF:
        raise KernelError("chain over the infinite blank end (claimed finite)")
      return s
    if kind == "rule":
      rule, reps = info
      if reps is None:
        raise KernelError("rule applied forever (claimed finite)")
      return st.apply_rule(rule, reps, self.kb)
    raise KernelError(f"unknown move kind {kind}")

  def final_move(self, st, kind, info):
    """A move that ends the run: returns ("HALT", steps) or ("INF", reason)."""
    if kind == "halt":
      n = info
      h = st.run_to_halt(n + 1, self.tm)
      if h != n:
        raise KernelError(f"halts after {h} steps of the macro move, Quick_Sim says {n}")
      return ("HALT", h)
    if kind == "chain_inf":
      if st.chain(self.tm, self.kb) is not INF:
        raise KernelError("chain move is not over the infinite blank end")
      return ("INF", "chain move over the infinite blank end in the same state")
    if kind == "macro_inf":
      if not st.window_loops(self.tm, self.kb):
        raise KernelError("macro move does not loop inside its window")
      return ("INF", "macro move repeats a configuration inside its window")
    if kind == "rule_inf":
      rule = info
      if st.apply_rule(rule, None, self.kb) is not INF:
        raise KernelError("rule does not apply forever")
      return ("INF", f"rule {rule.num} applies forever (no run decreases)")
    raise KernelError(f"unknown final move {kind}")

  # ------------------------------------------------------------------------
  def verify_rule(self, rule, first, moves):
    """first: Quick_Sim's raw configuration at the start of the proof (counts
    in proof variables); moves: list of (kind, info) with info = n (macro),
    None (chain), (kernel_rule, reps) (rule). Sets rule.verified."""
    try:
      self._verify_rule(rule, first, moves)
      rule.verified = True
      rule.error = None
    except KernelError as e:
      rule.verified = False
      rule.error = str(e)
    return rule.verified

  def _verify_rule(self, rule, first, moves):
    if not moves:
      raise KernelError("empty proof")
    if rule.steps is None:
      raise KernelError("rule has no step count")
    L0, R0, q0, back0, d0 = first
    if (q0, back0, d0) != (rule.q, rule.back, rule.d):
      raise KernelError("proof start state differs from the rule")
    # sigma: proof variables -> rule variables, from the start configuration.
    sigma = {}
    for runs, rruns in ((L0, rule.L), (R0, rule.R)):
      if len(runs) < len(rruns) or (not rule.limited and len(runs) != len(rruns)):
        raise KernelError("proof start does not have the rule's shape")
      for (b, c), (rb, s) in zip(runs[len(runs) - len(rruns) :], rruns):
        if b != rb:
          raise KernelError("proof start block differs from the rule")
        if s[0] == "inf" or c is INF:
          if not (s[0] == "inf" and c is INF):
            raise KernelError("blank end mismatch")
          continue
        target = s[1] if s[0] == "const" else add(var(s[1]), s[2])
        if type(c) is int:
          if not is_zero(sub(c, target)):
            raise KernelError("constant run differs from the rule")
          continue
        vs = c.variables()
        if len(vs) != 1 or not is_linear(c) or c.t.get(((next(iter(vs)), 1),)) != 1:
          raise KernelError(f"proof start count {c} is not x + const")
        (x,) = vs
        _assign(sigma, x, sub(target, norm(c.const())))
    # The kernel's own run of the proof, from the rule's start shape.
    st = rule.start_state(self.k)
    total = 0
    positive = False
    for kind, info in moves:
      if kind == "rule":
        sub_rule, reps = info
        if sub_rule is None or not sub_rule.verified:
          raise KernelError("proof uses an unverified rule")
        if reps is None:
          raise KernelError("proof applies a rule forever")
        if isinstance(reps, Poly):
          if not reps.variables() <= set(sigma):
            raise KernelError("repetition count uses a variable outside the rule")
          reps = subst(reps, sigma)
        total = add(total, st.apply_rule(sub_rule, reps, self.kb))
        positive = positive or sub_rule.positive
      else:
        total = add(total, self.move(st, kind, info))
        if kind == "macro":
          positive = True
    for runs, diffs in ((rule.L, rule.dL), (rule.R, rule.dR)):
      for (b, s), dv in zip(runs, diffs):
        if s[0] != "var" and dv != 0:
          raise KernelError("a constant run changes")
    end = rule.start_state(self.k, shift=1)
    if st != end:
      raise KernelError(f"proof end differs from the rule result:\n  kernel {st}\n  rule   {end}")
    if not is_zero(sub(total, rule.steps)):
      raise KernelError(f"step count {total} differs from the rule's {rule.steps}")
    rule.positive = positive


def nonzeros(st):
  """Nonzero cells (at a halt: before the halting transition, which writes
  nothing here; the usual Sigma convention counts it as writing a 1)."""
  tot = sum(1 for c in (st.halt_cells or ()) if c)
  for runs in st.halves:
    for b, c in runs:
      ones = sum(1 for s in b if s)
      if ones:
        if c is INF:
          raise KernelError("infinitely many nonzero cells")
        tot = add(tot, mul(c, ones))
  return tot
