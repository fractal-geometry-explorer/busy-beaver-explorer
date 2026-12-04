#!/usr/bin/env python3
"""tqs: Ligocki's Quick_Sim, pinned, with every move it makes re-checked by an
independent kernel (kernel.py).

Quick_Sim (github.com/sligocki/busy-beaver, MIT licence) finds the macro moves,
chain moves and proved rules; this driver records each move of the main run and
each step of every rule proof, converts them to plain data, and hands them to
kernel.py, which does not import Quick_Sim. A result is reported as
"kernel-checked" only if every move from the start configuration to the result
was verified, including every rule used (by replaying its proof).

Usage:
  python3 tqs.py MACHINE [--seconds S] [--block-size K] [--no-backsymbol]
                 [--check all|rules|none] [--json out.json] [--start start.json]
                 [-- extra Quick_Sim options]

See README.md.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import kernel as K  # noqa: E402

QS_COMMIT = "6aa0e127adbf7a6d613d42eb91e2df3840a3191f"


def qs_code_dir():
  d = os.environ.get("TQS_QS_CODE")
  if d:
    return d
  return os.path.join(os.path.expanduser("~/.cache/tqs"), f"busy-beaver-{QS_COMMIT[:12]}", "Code")


def import_qs():
  code = qs_code_dir()
  if not os.path.exists(os.path.join(code, "Quick_Sim.py")):
    sys.exit(f"Quick_Sim not found at {code}; run tools/tqs/fetch_quicksim.sh first (or set TQS_QS_CODE)")
  if code not in sys.path:
    sys.path.insert(0, code)
  # Imported here so that kernel.py stays independent.
  global IO, io_pb2, Algebraic_Expression, NatExpr, Block_Finder, Proof_System, Simulator, Turing_Machine, Tape
  import IO  # noqa
  import io_pb2  # noqa
  import Algebraic_Expression  # noqa
  import NatExpr  # noqa
  from Macro import Block_Finder, Proof_System, Simulator, Turing_Machine, Tape  # noqa


# --------------------------------------------------------------------------
# Export of Quick_Sim objects to plain data
# --------------------------------------------------------------------------


class Unsupported(Exception):
  pass


def ex_num(num):
  if isinstance(num, int):
    return num
  if getattr(num, "is_inf", False):
    return K.INF
  if isinstance(num, NatExpr.ConstInt):
    return num.val
  if isinstance(num, Algebraic_Expression.Expression):
    return ex_expr(num)
  try:
    v = num.try_eval()
  except Exception:
    v = None
  if isinstance(v, int):
    return v
  raise Unsupported(f"count of type {type(num).__name__}")


def ex_coef(c):
  if isinstance(c, (int, Fraction)):
    return Fraction(c)
  if isinstance(c, NatExpr.ConstInt):
    return Fraction(c.val)
  try:
    v = c.try_eval()
  except Exception:
    v = None
  if isinstance(v, int):
    return Fraction(v)
  raise Unsupported(f"coefficient of type {type(c).__name__}")


def ex_expr(e):
  t = {}
  const = ex_coef(e.const)
  if const:
    t[()] = const
  for term in e.terms:
    mono = {}
    for vp in term.vars:
      if not isinstance(vp.pow, int):
        raise Unsupported("symbolic power")
      mono[vp.var.id] = mono.get(vp.var.id, 0) + vp.pow
    m = tuple(sorted(mono.items()))
    t[m] = t.get(m, 0) + ex_coef(term.coef)
  return K.norm(K.Poly(t))


def ex_sym(sym):
  if isinstance(sym, int):
    return (int(sym),)
  if isinstance(sym, tuple):
    out = []
    for s in sym:
      if not isinstance(s, int):
        raise Unsupported(f"nested symbol {type(s).__name__}")
      out.append(int(s))
    return tuple(out)
  raise Unsupported(f"symbol of type {type(sym).__name__}")


def ex_state(state):
  if isinstance(state, Turing_Machine.Backsymbol_Macro_Machine_State):
    base = state.base_state
    if not isinstance(base, Turing_Machine.Simple_Machine_State):
      raise Unsupported(f"state of type {type(base).__name__}")
    return int(base), ex_sym(state.back_symbol)
  if isinstance(state, Turing_Machine.Simple_Machine_State):
    return int(state), None
  raise Unsupported(f"state of type {type(state).__name__}")


def ex_half(half):
  return [(ex_sym(b.symbol), ex_num(b.num)) for b in half]


def ex_cfg(tape, state, d):
  q, back = ex_state(state)
  return (ex_half(tape.tape[0]), ex_half(tape.tape[1]), q, back, int(d))


# --------------------------------------------------------------------------
# Hooks
# --------------------------------------------------------------------------


class Recorder:
  """Collects the moves of the main run and the proofs, and checks them."""

  def __init__(self, checker, check_mode):
    self.checker = checker
    self.check_mode = check_mode
    self.proof_stack = []
    self.on_top_event = None
    self.last_apply = None
    self.krules = {}  # id(qs rule) -> (qs rule, kernel rule)

  def krule(self, rule):
    ent = self.krules.get(id(rule))
    if ent is not None and ent[0] is rule:
      return ent[1]
    try:
      if not isinstance(rule, Proof_System.Diff_Rule):
        raise Unsupported(f"{type(rule).__name__} is not checked by the kernel")
      it = rule.initial_tape
      spec = []
      for half in it.tape:
        hs = []
        for b in half:
          n = b.num
          if getattr(n, "is_inf", False):
            s = ("inf",)
          elif isinstance(n, Algebraic_Expression.Expression) and not n.is_const:
            if not n.is_var_plus_const():
              raise Unsupported("rule start count is not x + const")
            s = ("var", n.variable_restricted().id, int(ex_coef(n.const)))
          else:
            s = ("const", ex_num(n))
          hs.append((ex_sym(b.symbol), s))
        spec.append(hs)
      diffs = []
      for half in rule.diff_tape.tape:
        ds = []
        for b in half:
          if getattr(b.num, "is_inf", False):
            ds.append(0)
          else:
            v = ex_num(b.num)
            if not isinstance(v, int):
              raise Unsupported("non-constant diff")
            ds.append(v)
        diffs.append(ds)
      q, back = ex_state(rule.initial_state)
      steps = ex_num(rule.num_steps) if rule.num_steps is not None else None
      kr = K.Rule(rule.num, spec[0], spec[1], q, back, int(it.dir), diffs[0], diffs[1], steps, rule.is_limited)
      kr.error = "not yet verified"
    except Unsupported as e:
      kr = K.Rule(rule.num, [], [], None, None, None, [], [], None, False)
      kr.error = f"unsupported: {e}"
      kr.unsupported = True
    self.krules[id(rule)] = (rule, kr)
    return kr

  def ensure_verified(self, rule):
    """Verify a Quick_Sim rule, first verifying the rules its proof uses."""
    kr = self.krule(rule)
    if kr.verified or getattr(kr, "tried", False):
      return kr
    kr.tried = True
    if getattr(kr, "unsupported", False):
      return kr
    trace = getattr(rule, "_tqs_trace", None)
    if trace is None:
      kr.error = "no proof trace recorded"
      return kr
    if trace.get("unsupported"):
      kr.error = f"proof trace: {trace['unsupported']}"
      return kr
    moves = []
    for kind, info in trace["moves"]:
      if kind == "rule":
        sub_rule, reps = info
        info = (self.ensure_verified(sub_rule), reps)
      moves.append((kind, info))
    self.checker.verify_rule(kr, trace["first"], moves)
    return kr


REC: Recorder | None = None
_UNSET = object()


def _classify(sim, counts, op):
  inf_reason = getattr(sim, "inf_reason", None) if op == Turing_Machine.INF_REPEAT else None
  if op in (Turing_Machine.HALT, Turing_Machine.UNDEFINED):
    return "halt"
  if inf_reason == io_pb2.INF_PROOF_SYSTEM:
    return "rule_inf"
  if inf_reason == io_pb2.INF_CHAIN_STEP:
    return "chain_inf"
  if inf_reason == io_pb2.INF_MACRO_STEP:
    return "macro_inf"
  if sim.num_rule_moves > counts[2]:
    return "rule"
  if sim.num_chain_moves > counts[1]:
    return "chain"
  if sim.num_macro_moves > counts[0]:
    return "macro"
  if op == Turing_Machine.RUNNING:
    return "noop"
  return f"other:{op}"


def install_hooks():
  Sim = Simulator.Simulator
  PS = Proof_System.Proof_System
  orig_step = Sim._step
  orig_prove = PS._prove_rule
  orig_apply = PS.apply_rule
  orig_series = Proof_System.series_sum

  def _step(self, max_loops=None):
    rec = REC
    if rec is None or rec.check_mode == "none":
      return orig_step(self, max_loops=max_loops)
    if self.is_base_simulator:
      if rec.check_mode != "all":
        return orig_step(self, max_loops=max_loops)
      ctx = None
    else:
      if not rec.proof_stack:
        return orig_step(self, max_loops=max_loops)
      ctx = rec.proof_stack[-1]
      if ctx.get("unsupported"):
        return orig_step(self, max_loops=max_loops)
      if "first" not in ctx:
        try:
          ctx["first"] = ex_cfg(self.tape, self.state, self.dir)
        except Unsupported as e:
          ctx["unsupported"] = str(e)
          return orig_step(self, max_loops=max_loops)
    counts = (self.num_macro_moves, self.num_chain_moves, self.num_rule_moves)
    step0 = self.step_num if self.compute_steps else None
    rec.last_apply = None
    orig_step(self, max_loops=max_loops)
    kind = _classify(self, counts, self.op_state)
    info = None
    err = None
    try:
      if kind in ("macro", "halt"):
        info = ex_num(self.step_num - step0)
      elif kind == "rule":
        if rec.last_apply is None:
          raise Unsupported("rule move without a record")
        info = rec.last_apply
      elif kind == "rule_inf":
        if rec.last_apply is None:
          raise Unsupported("rule move without a record")
        info = rec.last_apply[0]
    except Unsupported as e:
      err = str(e)
    except Exception as e:  # step counts unavailable
      err = f"{type(e).__name__}: {e}"
    if ctx is not None:
      if err:
        ctx["unsupported"] = err
      elif kind != "noop":
        ctx["moves"].append((kind, info))
      return
    stepsd = None
    if step0 is not None and self.step_num is not None and kind not in ("halt",):
      try:
        stepsd = ex_num(self.step_num - step0)
      except Exception:
        stepsd = None
    rec.on_top_event(kind, info, err, stepsd, self)

  def _prove_rule(self, *a, **kw):
    rec = REC
    if rec is None or rec.check_mode == "none":
      return orig_prove(self, *a, **kw)
    ctx = {"moves": []}
    rec.proof_stack.append(ctx)
    try:
      rule = orig_prove(self, *a, **kw)
    finally:
      rec.proof_stack.pop()
    if rule is not None and not hasattr(rule, "_tqs_trace"):
      rule._tqs_trace = ctx
    return rule

  def apply_rule(self, rule, start_config):
    rec = REC
    if rec is None or rec.check_mode == "none":
      return orig_apply(self, rule, start_config)
    rec._reps = _UNSET
    ok, other = orig_apply(self, rule, start_config)
    if ok:
      try:
        reps = rec._reps
        reps = None if reps is _UNSET else ex_num(reps)
        rec.last_apply = (rule, reps)
      except Unsupported:
        rec.last_apply = None
    return ok, other

  def series(expr, k, N):
    rec = REC
    if rec is not None:
      rec._reps = N
    return orig_series(expr, k, N)

  Sim._step = _step
  PS._prove_rule = _prove_rule
  PS.apply_rule = apply_rule
  Proof_System.series_sum = series


# --------------------------------------------------------------------------
# Run
# --------------------------------------------------------------------------


def build_options(extra):
  from optparse import OptionParser

  parser = OptionParser()
  parser.add_option("--max-loops", type=int, default=0)
  parser.add_option("--bf-loops", type=int, default=10_000)
  parser.add_option("--freeze-prover", action="store_true")
  parser.add_option("-q", "--quiet", action="store_true", default=True)
  parser.add_option("-v", "--verbose", action="store_true", default=False)
  Simulator.add_option_group(parser, default_prover_level=Proof_System.MAX_PROVER_LEVEL)
  Block_Finder.add_option_group(parser)
  options, args = parser.parse_args(extra)
  options.verbose_simulator = options.verbose
  options.verbose_prover = options.verbose
  options.verbose_block_finder = False
  options.print_rules = False
  return options


def parse_count(s):
  """'123', '1e400', '3.5e12' -> exact int."""
  from fractions import Fraction

  s = str(s).strip().lower().replace("_", "")
  if "e" in s:
    m, e = s.split("e")
    return int(Fraction(m) * 10 ** int(e))
  return int(s)


def big_str(n):
  if isinstance(n, int):
    s = str(n)
    if len(s) > 60:
      return f"{s[:20]}...{s[-20:]} ({len(s)} digits)"
    return s
  return str(n)


def make_machine(machine, block_size, back, options):
  tm = IO.get_tm(machine)
  if not block_size:
    bf_info = io_pb2.BlockFinderInfo()
    bf_info.parameters.compression_search_loops = options.bf_loops
    bf_info.parameters.mult_sim_loops = options.bf_loops
    bf_info.parameters.max_block_mult = options.max_block_mult
    bf_info.parameters.block_mult = options.block_mult
    bf_info.parameters.max_block_size = 0
    Block_Finder.block_finder(tm, options, bf_info.parameters, bf_info.result)
    block_size = bf_info.result.best_block_size
  m = tm
  if block_size != 1:
    m = Turing_Machine.Block_Macro_Machine(m, block_size)
  if back:
    m = Turing_Machine.Backsymbol_Macro_Machine(m)
  return m, block_size


FULL_COMPARE_EVERY = 256


def run(machine, seconds=60.0, block_size=None, back=True, check="all", extra=(), max_loops=0, start=None, log=None,
        stop_when=None):
  """Run Quick_Sim on `machine` with the kernel checking every move. Returns a
  report dict (see README). `stop_when(kernel_state, steps)` may end the run
  early (it is called after every checked move)."""
  import_qs()
  options = build_options(list(extra))
  options.max_loops = max_loops
  m, block_size = make_machine(machine, block_size, back, options)
  checker = K.Checker(machine, block_size, back)
  rec = Recorder(checker, check)
  global REC
  REC = rec
  install_hooks_once()

  sim = Simulator.Simulator(m, options)
  if start is not None:
    load_start(sim, start, block_size, back)

  report = {
    "machine": machine,
    "quick_sim_commit": QS_COMMIT,
    "kernel": K.KERNEL_VERSION,
    "block_size": block_size,
    "backsymbol": back,
    "check": check,
  }
  st = {"state": None, "steps": 0, "moves": 0, "ok": True, "failure": None, "verdict": None, "counts": {},
        "stopped": False}
  if check == "all":
    try:
      st["state"] = checker.state(ex_cfg(sim.tape, sim.state, sim.dir))
    except (Unsupported, K.KernelError) as e:
      st["ok"], st["failure"] = False, f"start: {e}"
    want = checker.blank() if start is None else start_state(start, block_size)
    if st["ok"] and st["state"] != want:
      st["ok"], st["failure"] = False, "Quick_Sim's start tape is not the requested start configuration"
    if start is not None and st["state"] is not None:
      report["start_config"] = cfg_json(st["state"])
      report["start_config_sha256"] = cfg_hash(report["start_config"])

  def on_top(kind, info, err, stepsd, s):
    st["counts"][kind] = st["counts"].get(kind, 0) + 1
    if not st["ok"] or kind == "noop":
      return
    st["moves"] += 1
    ks = st["state"]
    try:
      if err:
        raise K.KernelError(f"cannot export the move: {err}")
      if kind in ("macro", "chain", "rule"):
        if kind == "rule":
          rule, reps = info
          kr = rec.ensure_verified(rule)
          if not kr.verified:
            raise K.KernelError(f"rule {rule.num} not verified: {kr.error}")
          got = checker.move(ks, kind, (kr, reps))
        else:
          got = checker.move(ks, kind, info)
        if stepsd is not None and not K.is_zero(K.sub(stepsd, got)):
          raise K.KernelError(f"step count {got} differs from Quick_Sim's {stepsd}")
        st["steps"] = K.add(st["steps"], got)
        if s.op_state == Turing_Machine.RUNNING and (st["moves"] % FULL_COMPARE_EVERY == 0 or st["moves"] < 64):
          qs = checker.state(ex_cfg(s.tape, s.state, s.dir))
          if qs != ks:
            raise K.KernelError(f"Quick_Sim's tape differs from the kernel's:\n  kernel {ks}\n  qs     {qs}")
        if stop_when is not None and stop_when(ks, st["steps"]):
          st["stopped"] = True
      else:
        if kind == "rule_inf":
          info = rec.ensure_verified(info)
          if not info.verified:
            raise K.KernelError(f"rule {info.num} not verified: {info.error}")
        v = checker.final_move(ks, kind, info)
        if v[0] == "HALT":
          st["steps"] = K.add(st["steps"], v[1])
          st["verdict"] = ("HALT", "halting transition reached")
        else:
          st["verdict"] = v
    except (K.KernelError, Unsupported) as e:
      st["ok"] = False
      st["failure"] = f"loop {s.num_loops} ({kind}): {e}"

  rec.on_top_event = on_top

  t0 = time.time()
  deadline = t0 + seconds
  last_log = t0
  while sim.op_state == Turing_Machine.RUNNING and time.time() < deadline and not st["stopped"]:
    if max_loops and sim.total_loops >= max_loops:
      break
    sim.loop_run(100)
    if log and time.time() - last_log > 30:
      last_log = time.time()
      print(f"[tqs] {time.time()-t0:.0f}s loops={sim.total_loops} rules={sim.prover.num_rules if sim.prover else 0} "
            f"kernel_ok={st['ok']}", file=log, flush=True)

  op = sim.op_state
  qs_result = {
    Turing_Machine.RUNNING: "RUNNING",
    Turing_Machine.HALT: "HALT",
    Turing_Machine.UNDEFINED: "HALT",
    Turing_Machine.INF_REPEAT: "INF",
  }.get(op, str(op))
  report["quick_sim_result"] = qs_result
  report["seconds"] = round(time.time() - t0, 2)
  report["loops"] = sim.total_loops
  if sim.compute_steps and sim.step_num is not None:
    try:
      report["quick_sim_steps"] = big_str(ex_num(sim.step_num))
    except Exception:
      report["quick_sim_steps"] = str(sim.step_num)
  if qs_result == "INF":
    report["quick_sim_inf_reason"] = io_pb2.InfReason.Name(sim.inf_reason)
  if sim.prover:
    report["rules_proved"] = sim.prover.num_rules
  kr_all = [kr for (_, kr) in rec.krules.values()]
  report["rules_checked"] = sum(1 for kr in kr_all if getattr(kr, "tried", False))
  report["rules_verified"] = sum(1 for kr in kr_all if kr.verified)
  report["rules_failed"] = [
    {"rule": kr.num, "error": kr.error} for kr in kr_all if getattr(kr, "tried", False) and not kr.verified
  ][:20]
  if check == "all":
    report["kernel_moves"] = st["moves"]
    report["move_kinds"] = st["counts"]
    report["kernel_ok"] = st["ok"]
    if st["failure"]:
      report["kernel_failure"] = st["failure"]
    if st["ok"]:
      report["trust"] = "kernel-checked"
      report["steps"] = big_str(st["steps"])
      report["steps_exact"] = str(st["steps"])
      if st["verdict"]:
        report["verdict"] = st["verdict"][0]
        report["verdict_reason"] = st["verdict"][1]
        if st["verdict"][0] == "HALT":
          report["nonzeros"] = str(K.nonzeros(st["state"]))
      else:
        report["verdict"] = "UNDECIDED"
        # Final agreement with Quick_Sim (full compare).
        try:
          qs = checker.state(ex_cfg(sim.tape, sim.state, sim.dir))
          report["final_agrees_with_quick_sim"] = qs == st["state"]
        except Exception as e:
          report["final_agrees_with_quick_sim"] = f"not compared: {e}"
        report["final_config"] = cfg_json(st["state"])
        report["final_config_sha256"] = cfg_hash(report["final_config"])
    else:
      report["verdict"] = qs_result if qs_result != "RUNNING" else "UNDECIDED"
      report["trust"] = "unchecked"
  else:
    report["verdict"] = qs_result if qs_result != "RUNNING" else "UNDECIDED"
    report["trust"] = "unchecked"
  report["_kernel_state"] = st["state"]
  return report


_HOOKED = False


def install_hooks_once():
  global _HOOKED
  if not _HOOKED:
    install_hooks()
    _HOOKED = True


def cfg_hash(cj):
  import hashlib

  return hashlib.sha256(json.dumps(cj, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def cfg_json(st):
  """A kernel State as JSON, in the same format as --start (far end first on
  both sides; the blank ends are left out)."""

  def half(runs):
    out = []
    for b, c in runs:
      if c is K.INF:
        continue
      out.append(["".join(map(str, b)), str(c)])
    return out

  return {
    "left": half(st.halves[0]),
    "state": "ABCDEFGHIJKLMNOP"[st.q],
    "dir": "R" if st.d == K.RIGHT else "L",
    "right": half(st.halves[1]),
  }


def expand_state(st, limit=10**7):
  """(state letter, head index, tape string) of a kernel State whose counts
  are all concrete, with the blank ends trimmed (head index relative to the
  first nonzero cell; the tape string is '' for a blank tape)."""
  cells = []
  for runs in (st.halves[0], list(reversed(st.halves[1]))):
    part = []
    for b, c in runs:
      if c is K.INF:
        continue
      if not isinstance(c, int):
        raise ValueError("symbolic count")
      if c * len(b) > limit:
        raise ValueError("tape too long to expand")
      part.extend(list(b) * c)
    cells.append(part)
  L, R = cells
  tape = L + R
  head = len(L) if st.d == K.RIGHT else len(L) - 1
  a = 0
  while a < len(tape) and not tape[a]:
    a += 1
  b = len(tape)
  while b > a and not tape[b - 1]:
    b -= 1
  s = "".join(map(str, tape[a:b]))
  return "ABCDEFGHIJKLMNOP"[st.q], (head - a if s else 0), s


def start_runs(start, k):
  """Parse a start configuration (see README): returns (L, R, q, d) with L, R
  lists of (block, count) far-first, blank ends not included."""

  def blocks(runs, right):
    out = []
    for word, cnt in runs:
      if not word or len(word) % k or set(word) - {"0", "1"}:
        raise SystemExit(f"start word {word!r}: must be 0/1 and its length a multiple of the block size {k}")
      bl = [tuple(int(ch) for ch in word[i : i + k]) for i in range(0, len(word), k)]
      if right:
        bl.reverse()  # far-first on the right half means right to left
      cnt = int(cnt)
      if cnt < 0:
        raise SystemExit("negative count in start configuration")
      if len(set(bl)) == 1:
        K.push_run(out, bl[0], cnt * len(bl))
      else:
        if cnt > 64:
          raise SystemExit(f"start word {word!r} with {cnt} copies: use a word of one block, or fewer copies")
        for _ in range(cnt):
          for b in bl:
            K.push_run(out, b, 1)
    return out

  d = K.RIGHT if start.get("dir", "R") == "R" else K.LEFT
  q = ord(start["state"]) - ord("A")
  return blocks(start["left"], False), blocks(start["right"], True), q, d


def start_state(start, k):
  """The kernel's own reading of a start configuration."""
  L, R, q, d = start_runs(start, k)
  z = (0,) * k
  return K.State([(z, K.INF)] + L, [(z, K.INF)] + R, q, d, k)


def load_start(sim, start, block_size, back):
  """Put a start configuration on Quick_Sim's tape. In back-symbol mode the
  block just behind the head becomes the back symbol."""
  k = block_size
  L, R, q, d = start_runs(start, k)
  zero = (0,) * k
  mk = (lambda b: b[0]) if k == 1 else (lambda b: Turing_Machine.Block_Symbol(b))
  back_sym = None
  if back:
    behind = L if d == K.RIGHT else R
    if behind:
      b, c = behind[-1]
      if c > 1:
        behind[-1] = (b, c - 1)
      else:
        behind.pop()
      back_sym = mk(b)
    else:
      back_sym = mk(zero)
  tape = Tape.Chain_Tape()
  tape.init(mk(zero), d, sim.options)
  tape.tape[0] = [Tape.Repeated_Symbol(mk(zero), NatExpr.InfNat())] + [Tape.Repeated_Symbol(mk(b), c) for b, c in L]
  tape.tape[1] = [Tape.Repeated_Symbol(mk(zero), NatExpr.InfNat())] + [Tape.Repeated_Symbol(mk(b), c) for b, c in R]
  sim.tape = tape
  sim.dir = d
  base = Turing_Machine.Simple_Machine_State(q)
  sim.state = Turing_Machine.Backsymbol_Macro_Machine_State(base, back_sym) if back else base


def main():
  ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
  ap.add_argument("machine")
  ap.add_argument("--seconds", type=float, default=60)
  ap.add_argument("--max-loops", type=int, default=0)
  ap.add_argument("--block-size", "-n", type=int, default=0)
  ap.add_argument("--no-backsymbol", action="store_true")
  ap.add_argument("--check", choices=["all", "rules", "none"], default="all")
  ap.add_argument("--start", help="JSON file with a start configuration (see README)")
  ap.add_argument("--resume", help="continue from the final_config of an earlier report (a chunked long run)")
  ap.add_argument("--stop-steps", type=parse_count, default=0, help="stop once the checked step count passes this")
  ap.add_argument("--json", help="write the report here")
  ap.add_argument("--progress", action="store_true")
  ap.add_argument("--decider", action="store_true",
                  help="end with a line 'result HALTS|NONHALTING|UNKNOWN' (only kernel-checked verdicts count)")
  ap.add_argument("extra", nargs="*", help="Quick_Sim options after --")
  a = ap.parse_args()
  start = json.load(open(a.start)) if a.start else None
  offset = 0
  prev = None
  if a.resume:
    prev = json.load(open(a.resume))
    if prev.get("trust") != "kernel-checked" or "final_config" not in prev:
      sys.exit("--resume needs a kernel-checked report with a final_config")
    start = prev["final_config"]
    offset = int(prev.get("total_steps_exact", prev["steps_exact"]))
    a.block_size = a.block_size or prev["block_size"]
  stop = (lambda st, n: K.add(n, offset) > a.stop_steps) if a.stop_steps else None
  rep = run(
    a.machine,
    seconds=a.seconds,
    block_size=a.block_size or None,
    back=not a.no_backsymbol,
    check=a.check,
    extra=a.extra,
    max_loops=a.max_loops,
    start=start,
    log=sys.stderr if a.progress else None,
    stop_when=stop,
  )
  if prev is not None:
    rep["resumed_from_sha256"] = prev["final_config_sha256"]
    if rep.get("start_config_sha256") != prev["final_config_sha256"]:
      rep["trust"] = "unchecked"
      rep["kernel_failure"] = "start does not match the earlier report's final configuration"
    rep["chunks"] = prev.get("chunks", 1) + 1
  if offset and "steps_exact" in rep:
    rep["total_steps_exact"] = str(offset + int(rep["steps_exact"]))
    rep["total_steps"] = big_str(offset + int(rep["steps_exact"]))
  rep.pop("_kernel_state", None)
  out = json.dumps(rep, indent=1)
  if a.json:
    with open(a.json + ".tmp", "w") as f:
      f.write(out + "\n")
    os.replace(a.json + ".tmp", a.json)
  print(out)
  if a.decider:
    v = rep.get("verdict") if rep.get("trust") == "kernel-checked" else None
    print("result " + {"HALT": "HALTS", "INF": "NONHALTING"}.get(v, "UNKNOWN"))


if __name__ == "__main__":
  main()
