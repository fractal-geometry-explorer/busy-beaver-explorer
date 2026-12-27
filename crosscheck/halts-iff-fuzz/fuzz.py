#!/usr/bin/env python3
"""Differential test of a proved halts-iff map against raw simulation of the machine.

For a machine with a spec in specs/, Lean itself evaluates the map and the tape of each map state (the definitions
of the machine's lean/ folder, imported as compiled), and rawcheck.c runs the bare transition table:

  orbit   from blank tape the raw run must pass, in order, through the tape of every sampled state of the map's
          orbit, as far as RAW_BUDGET steps reach (all of the first ORBIT_DENSE states, then a geometric sample);
  fuzz    from the tape of a perturbed state s the raw run must reach the tape of next(s), or halt when the map
          says halt.  States inside the hypothesis of the Lean step lemma (the spec's fzDom) must agree; states
          outside it are run too and only counted.

usage: fuzz.py SPEC [SPEC...] [--budget N] [--fuzz N] [--seed N] [--json OUT]
"""
import argparse, importlib.util, json, os, random, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "crosscheck", "lean-ports"))
import leanrun  # noqa: E402

DRIVER = r"""
namespace Fz
open Lean Meta

inductive Res where
  | ok (xs : List Nat)
  | halt
  | out

unsafe def evalNatE (e : Expr) : MetaM Nat := do
  let e ← instantiateMVars e
  match e.nat? with
  | some n => return n
  | none => evalExpr Nat (mkConst ``Nat) e
unsafe def evalWord (e : Expr) : MetaM (List Bool) := do
  evalExpr (List Bool) (mkApp (mkConst ``List [Level.zero]) (mkConst ``Bool)) e
unsafe def evalBoolE (e : Expr) : MetaM Bool := do
  evalExpr Bool (mkConst ``Bool) e

/-- A tape term as runs `(count, word)`, read off the term itself: `blank`, `cons`, `app` and `rep` are taken as
they stand (their counts and words evaluated), anything else is unfolded.  So a tape with a run of 10^9 cells costs
no more than a short one, and what is printed is the tape of the Lean definition, not of a port of it. -/
unsafe def symTape (e : Expr) (fuel : Nat := 1000000) : MetaM (Array (Nat × List Bool)) := do
  let mut e := e
  let mut acc : Array (Nat × List Bool) := #[]
  for _ in [0:fuel] do
    e ← whnfCore (← instantiateMVars e)
    let f := e.getAppFn
    let args := e.getAppArgs
    if f.isConstOf ``TM.blank && args.size == 0 then return acc
    else if f.isConstOf ``TM.cons && args.size == 2 then
      acc := acc.push (1, [← evalBoolE args[0]!]); e := args[1]!
    else if f.isConstOf ``TM.app && args.size == 2 then
      acc := acc.push (1, ← evalWord args[0]!); e := args[1]!
    else if f.isConstOf ``TM.rep && args.size == 3 then
      acc := acc.push (← evalNatE args[0]!, ← evalWord args[1]!); e := args[2]!
    else
      match ← unfoldDefinition? e with
      | some e' => e := e'
      | none =>
        let e' ← whnf e
        if e' == e then throwError "symTape: stuck at {e}"
        e := e'
  throwError "symTape: out of fuel"

def showRuns (rs : Array (Nat × List Bool)) : String :=
  let parts := rs.toList.filterMap fun (n, w) =>
    if n == 0 || w.isEmpty then none else some s!"{n}*{String.ofList (w.map fun b => if b then '1' else '0')}"
  if parts.isEmpty then "-" else ",".intercalate parts

/-- `state LEFT RIGHT` for a configuration term -/
unsafe def symCfg (e : Expr) : MetaM String := do
  let e ← whnf e
  let args := e.getAppArgs
  unless e.getAppFn.isConstOf ``TM.Cfg.mk && args.size == 4 do throwError "symCfg: not a configuration: {e}"
  let st ← whnf args[3]!
  let l ← symTape args[1]!
  let r ← symTape args[2]!
  return s!"{st.getAppFn.constName!.getString!} {showRuns l} {showRuns r}"

def nums (xs : List Nat) : String := " ".intercalate (xs.map toString)
end Fz
"""

MAIN = r"""
namespace Fz
open Lean Meta
unsafe def cfgLine (xs : List Nat) : MetaM String := do symCfg (← mkAppM ``fzCfg #[toExpr xs])

unsafe def orbit (start : List Nat) (k0 : Nat) (ks : List Nat) : MetaM Unit := do
  let mut s := start
  let mut k := k0
  for target in ks do
    let mut stop := false
    while k < target do
      match fzNext s with
      | .ok s' => s := s'; k := k + 1
      | .halt => IO.println s!"E {k} halt"; stop := true; break
      | .out => IO.println s!"E {k} out"; stop := true; break
    if stop then return
    IO.println s!"O {k} | {nums s} | {← cfgLine s}"

unsafe def tests (xss : Array (List Nat)) : MetaM Unit := do
  for xs in xss do
    let d := if fzDom xs then 1 else 0
    let l ← cfgLine xs
    match fzNext xs with
    | .halt => IO.println s!"T | {nums xs} | {d} | {l} | halt"
    | .out => IO.println s!"T | {nums xs} | {d} | {l} | out"
    | .ok ys => IO.println s!"T | {nums xs} | {d} | {l} | ok | {nums ys} | {← cfgLine ys} | {fzCost xs}"
end Fz
"""


MAIN_T = r"""
namespace Fz
open Lean Meta Elab Term

/-- what the map says of a state of any type -/
inductive ResT (σ : Type) where
  | ok (s : σ)
  | halt
  | out

def one {σ : Type} [Repr σ] (s : σ) : String := (repr s).pretty 1000000000

/-- `n` steps of the map from `s`: `ok k state`, `halt k` or `out k` with `k` the steps made -/
def jump {σ : Type} [Repr σ] (f : σ → ResT σ) (s : σ) (n : Nat) : String := Id.run do
  let mut s := s
  for k in [0:n] do
    match f s with
    | .ok s' => s := s'
    | .halt => return s!"halt {k}"
    | .out => return s!"out {k}"
  return s!"ok {n} {one s}"

/-- a state written as a Lean term (as `Repr` prints it), elaborated at the state type -/
unsafe def parseState (str : String) : TermElabM Expr := do
  match Parser.runParserCategory (← getEnv) `term str with
  | .error e => throwError "state does not parse: {e}: {str}"
  | .ok stx =>
    let e ← elabTermEnsuringType stx (some (mkConst ``FzState))
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e

unsafe def jumpStr (e : Expr) (n : Nat) : TermElabM String := do
  evalExpr String (mkConst ``String) (← mkAppM ``fzJump #[e, toExpr n])

unsafe def cfgOf (e : Expr) : TermElabM String := do symCfg (← mkAppM ``fzCfg #[e])

unsafe def orbitT (start : String) (k0 : Nat) (ks : List Nat) : TermElabM Unit := do
  let mut e ← parseState start
  let mut k := k0
  for target in ks do
    let r ← jumpStr e (target - k)
    if r.startsWith "ok " then
      let str := " ".intercalate ((r.splitOn " ").drop 2)
      e ← parseState str
      k := target
      IO.println s!"O {k} | {str} | {← cfgOf e}"
    else
      let w := r.splitOn " "
      IO.println s!"E {k + w[1]!.toNat!} {w[0]!}"
      return

unsafe def testsT (lines : Array String) : TermElabM Unit := do
  for str in lines do
    let e ← parseState str
    let d ← evalExpr Bool (mkConst ``Bool) (← mkAppM ``fzDom #[e])
    let d := if d then 1 else 0
    let l ← cfgOf e
    let r ← jumpStr e 1
    if r.startsWith "ok " then
      let str' := " ".intercalate ((r.splitOn " ").drop 2)
      let e' ← parseState str'
      let c ← evalExpr Nat (mkConst ``Nat) (← mkAppM ``fzCost #[e])
      IO.println s!"T | {str} | {d} | {l} | ok | {str'} | {← cfgOf e'} | {c}"
    else if r.startsWith "halt" then IO.println s!"T | {str} | {d} | {l} | halt"
    else IO.println s!"T | {str} | {d} | {l} | out"

def readLines (p : String) : IO (Array String) := do
  return ((← IO.FS.readFile p).splitOn "\n").toArray.filter (· != "")
end Fz
"""


def term_mode(spec):
    return hasattr(spec, "STATE")


def lean_t(spec, body, lines=None, timeout=7200):
    """term mode: states are Lean terms of the type spec.STATE; `lines` go to Lean as a file of one term per line"""
    d = os.path.join(ROOT, spec.DIR)
    cost = "" if "fzCost" in spec.LEAN else "\ndef fzCost (_ : FzState) : Nat := 0\n"
    pre = (DRIVER + "\nopen TM\n" + MAIN_T.split("/-- a state written")[0] + "end Fz\n" + spec.LEAN
           + f"\nabbrev FzState := {spec.STATE}\n" + cost
           + "\ndef fzJump (s : FzState) (n : Nat) : String := Fz.jump fzNext s n\n"
           + "namespace Fz\nopen Lean Meta Elab Term\n/-- a state written" + MAIN_T.split("/-- a state written")[1])
    extra = [os.path.join(ROOT, x) for x in getattr(spec, "EXTRA_DIRS", [])]
    leanrun.build(d)
    path = [leanrun.LEANLIB, os.path.join(ROOT, "tools", "lean", "out"), os.path.join(d, "out")] + [os.path.join(x, "out") for x in extra]
    with tempfile.TemporaryDirectory() as td:
        inp = os.path.join(td, "inputs.txt")
        if lines is not None:
            open(inp, "w").write("".join(x + "\n" for x in lines))
        src = "".join(f"import {m}\n" for m in ["Lean"] + list(spec.IMPORTS)) + f'def INPUTS : String := "{inp}"\n' + pre + body + "\n"
        f = os.path.join(td, "DiffTest.lean")
        open(f, "w").write(src)
        r = subprocess.run([leanrun.LEAN, f], capture_output=True, text=True, timeout=timeout,
                           env=dict(os.environ, LEAN_PATH=":".join(path)), cwd=d)
    if r.returncode != 0:
        errs = [x for x in r.stdout.splitlines() if "error" in x][:8]
        raise RuntimeError("lean failed (exit %d):\n" % r.returncode + "\n".join(e[:400] for e in errs) + "\n" + r.stdout[-600:] + r.stderr[-1500:])
    return [x for x in r.stdout.splitlines() if x.strip()]


def lit(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def run_orbit(spec, start, k0, ks):
    if term_mode(spec):
        return lean_t(spec, f"\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 1000000 in\n#eval show Lean.Elab.Term.TermElabM Unit from unsafe Fz.orbitT {lit(start)} {k0} {leanrun.lean_list(ks)}\n")
    return lean(spec, f"\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 1000000 in\n#eval show Lean.MetaM Unit from unsafe Fz.orbit {leanrun.lean_list(start)} {k0} {leanrun.lean_list(ks)}\n")


import re
NUM = re.compile(r"(?<![\w.])\d+\b")


ALTS = []  # constructor names a spec declares interchangeable (spec.ALTS)


def mutate(rng, s):
    """a state term with one or a few of its numbers nudged, a truth value flipped, or a list entry dropped or doubled"""
    r = rng.random()
    alts = [m for m in re.finditer("|".join(sorted(map(re.escape, ALTS), key=len, reverse=True)), s)] if ALTS else []
    if alts and rng.random() < 0.4:
        m = rng.choice(alts)
        return s[:m.start()] + rng.choice([a for a in ALTS if a != m.group()]) + s[m.end():]
    nums = list(NUM.finditer(s))
    if r < 0.7 and nums:
        picks = [rng.choice(nums)] if r < 0.5 else [m for m in nums if rng.random() < 0.4]
        out, last = [], 0
        for m in sorted(picks, key=lambda m: m.start()):
            out.append(s[last:m.start()])
            out.append(str(max(0, int(m.group()) + rng.choice([-3, -2, -1, 1, 2, 3, 4, 5]))))
            last = m.end()
        return "".join(out) + s[last:]
    if r < 0.78 and ("true" in s or "false" in s):
        bs = list(re.finditer(r"\b(true|false)\b", s))
        m = rng.choice(bs)
        return s[:m.start()] + ("false" if m.group() == "true" else "true") + s[m.end():]
    lists = [m for m in re.finditer(r"\[([^\[\]]+)\]", s)]
    if lists:
        m = rng.choice(lists)
        items, depth, cur = [], 0, ""
        for ch in m.group(1):
            if ch == "," and depth == 0:
                items.append(cur.strip()); cur = ""
            else:
                depth += ch in "({"; depth -= ch in ")}"; cur += ch
        items.append(cur.strip())
        i = rng.randrange(len(items))
        if rng.random() < 0.5 and len(items) > 1:
            del items[i]
        else:
            items.insert(i, items[i])
        return s[:m.start()] + "[" + ", ".join(items) + "]" + s[m.end():]
    return s


def term_gen(spec, rng, n, seeds):
    ALTS[:] = getattr(spec, "ALTS", [])
    seeds = [s for s in seeds if len(s) <= getattr(spec, "SEED_MAXLEN", 400)] + list(getattr(spec, "SEEDS", []))
    # small states only: the raw run has to finish a map step within the per-state budget
    smax = getattr(spec, "SEED_MAX", 3000)
    size = lambda t: sum(int(x) for x in NUM.findall(t))
    shrunk = [NUM.sub(lambda m: m.group() if int(m.group()) <= 60 else str(20 + int(m.group()) % 40), s) for s in seeds[:60]]
    seeds = [s for s in seeds if size(s) <= smax] + shrunk
    out, seen = [], set()
    pool = list(dict.fromkeys(seeds))
    tries = 0
    while len(out) < n and tries < 60 * n and pool:
        tries += 1
        t = mutate(rng, rng.choice(pool))
        if rng.random() < 0.3:
            t = mutate(rng, t)
        if t not in seen and size(t) <= 2 * smax:
            seen.add(t); out.append(t)
            if rng.random() < 0.2:
                pool.append(t)
    return out


def expand(cfg, cap):
    """`state LEFT RIGHT` with run-length tapes to plain cells; None if a side has more than `cap` cells"""
    st, l, r = cfg.split()
    out = [st]
    for side in (l, r):
        if side == "-":
            out.append("-")
            continue
        n = sum(int(p.split("*")[0]) * len(p.split("*")[1]) for p in side.split(","))
        if n > cap:
            return None
        s = "".join(p.split("*")[1] * int(p.split("*")[0]) for p in side.split(",")).rstrip("0")
        out.append(s or "-")
    return " ".join(out)


def load(path):
    sp = importlib.util.spec_from_file_location("spec", path)
    m = importlib.util.module_from_spec(sp)
    sp.loader.exec_module(m)
    return m


def lean(spec, body, inputs=None, timeout=7200):
    d = os.path.join(ROOT, spec.DIR)
    cost = "" if "fzCost" in spec.LEAN else "\ndef fzCost (_ : List Nat) : Nat := 0\n"  # 0: no step count claimed
    pre = DRIVER + "\nopen TM\n" + spec.LEAN + cost + MAIN
    extra = [os.path.join(ROOT, x) for x in getattr(spec, "EXTRA_DIRS", [])]
    return leanrun.lean_lines(d, ["Lean"] + list(spec.IMPORTS), pre + body, extra_dirs=extra, inputs=inputs, timeout=timeout)


class Raw:
    def __init__(self, machine):
        exe = os.path.join(tempfile.gettempdir(), "halts-iff-fuzz-rawcheck")
        src = os.path.join(HERE, "rawcheck.c")
        if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
            subprocess.run(["gcc", "-O2", "-o", exe, src], check=True)
        self.p = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        self.p.stdin.write(f"M {machine}\n")

    def set(self, cfg):
        self.p.stdin.write(f"S {cfg}\n")

    def ask(self, cmd):
        self.p.stdin.write(cmd + "\n")
        self.p.stdin.flush()
        a = self.p.stdout.readline().split()
        return a[0], int(a[1]), int(a[2])

    def close(self):
        self.p.stdin.close()
        self.p.wait()


def orbit_test(spec, budget, dense, cap, log):
    """the raw run from blank tape (or the spec's START_CFG) against the map's orbit"""
    raw = Raw(getattr(spec, "RAW_TNF", spec.MACHINE))
    raw.set(getattr(spec, "START_CFG", "A - -"))
    start, k0 = (spec.START if term_mode(spec) else list(spec.START)), 0
    kmax = getattr(spec, "ORBIT_KMAX", 10 ** 7)
    ks = list(range(0, min(dense, kmax) + 1))
    res = dict(matched=0, last_k=None, raw_steps=0, end="budget", mismatch=None)
    first = True
    while True:
        lines = run_orbit(spec, start, k0, ks)
        done = False
        for ln in lines:
            if ln.startswith("O "):
                k, xs, cfg = [x.strip() for x in ln[2:].split("|")]
                cfg = expand(cfg, cap)
                if cfg is None:
                    res["end"] = f"tape over {cap} cells at orbit state {k}"
                    done = True
                    break
                left = budget - res["raw_steps"]
                ans, n, tot = raw.ask(f"T {0 if first else 1} {cfg} {left}")
                first = False
                res["raw_steps"] = tot
                if ans == "ok":
                    res["max_gap"] = max(res.get("max_gap", 0), tot - res.get("last_raw", 0))
                    res["last_raw"] = tot
                    res["matched"] += 1
                    res["last_k"] = int(k)
                    start, k0 = (xs if term_mode(spec) else [int(x) for x in xs.split()]), int(k)
                elif ans == "budget":
                    res["end"] = "budget"
                    res["seeking_k"] = int(k)
                    # raw steps spent looking for the next sample, against the longest earlier wait between samples
                    res["wait"] = tot - res.get("last_raw", 0)
                    done = True
                    break
                else:
                    res["end"] = "MISMATCH"
                    res["mismatch"] = f"seeking orbit state {k} ({xs}) the raw run answered {ans} after {tot} steps"
                    done = True
                    break
            elif ln.startswith("E "):
                _, k, why = ln.split()
                if why == "halt":
                    ans, n, tot = raw.ask(f"H {budget - res['raw_steps']}")
                    res["raw_steps"] = tot
                    res["end"] = "halt confirmed" if ans == "halt" else "MISMATCH"
                    if ans != "halt":
                        res["mismatch"] = f"map halts after state {k}; raw run: {ans} after {tot} steps"
                else:
                    res["end"] = f"map undefined at orbit state {k}"
                done = True
                break
            elif ln.startswith("BIG"):
                res["end"] = f"tape over {cap} cells at orbit state {ln.split()[1]}"
                done = True
                break
        if done:
            break
        if k0 >= kmax:
            res["end"] = f"map step cap ({kmax})"
            break
        step, nxt, ks = max(1, k0 // 8), k0, []  # the next stretch: up to 4 times as far, 24 samples
        for _ in range(24):
            nxt += step
            if nxt <= kmax:
                ks.append(nxt)
        if not ks:
            res["end"] = f"map step cap ({kmax})"
            break
        log(f"   orbit: {res['matched']} states matched, map step {k0}, raw step {res['raw_steps']}")
    raw.close()
    return res


def default_gen(spec, rng, n, seeds):
    """perturbed states: orbit states with coordinates nudged, and small random vectors"""
    out, seen = [], set()

    def add(v):
        t = tuple(v)
        if t not in seen and all(x >= 0 for x in t):
            seen.add(t)
            out.append(list(t))

    seeds = [s for s in seeds if s and sum(s) <= getattr(spec, 'SEED_MAX', 3000)]
    L = len(spec.START)
    lens = getattr(spec, "LENS", [L])
    box = getattr(spec, "BOX", None)
    if box is None:  # every small state, when that is at most half the sample
        box = max((b for b in range(1, 40) if (b + 1) ** L <= n // 2), default=0)
    if box:
        import itertools
        for v in itertools.product(range(box + 1), repeat=L):
            add(v)
    tries = 0
    while len(out) < n and tries < 50 * n:
        tries += 1
        r = rng.random()
        if seeds and r < 0.45:
            v = list(rng.choice(seeds))
            i = rng.randrange(len(v))
            v[i] += rng.choice([-3, -2, -1, 1, 2, 3, 4, 5])
            add(v)
        elif seeds and r < 0.7:
            v = [x + rng.choice([-2, -1, 0, 0, 1, 2, 3]) for x in rng.choice(seeds)]
            add(v)
        elif r < 0.9:
            add([rng.randrange(0, 14) for _ in range(rng.choice(lens))])
        else:
            add([rng.randrange(0, 90) for _ in range(rng.choice(lens))])
    return out


def fuzz_test(spec, nfuzz, seed, per_budget, cap, log):
    rng = random.Random(seed)
    if term_mode(spec):
        lines = run_orbit(spec, spec.START, 0, list(range(0, min(120, getattr(spec, "ORBIT_KMAX", 120)) + 1)))
        seeds = [ln[2:].split("|")[1].strip() for ln in lines if ln.startswith("O ")]
        gen = getattr(spec, "gen", None)
        states = gen(rng, nfuzz, seeds) if gen else term_gen(spec, rng, nfuzz, seeds)
        lines = lean_t(spec, "\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 1000000 in\n#eval show Lean.Elab.Term.TermElabM Unit from unsafe do\n  Fz.testsT (← Fz.readLines INPUTS)\n", lines=states)
    else:
        lines = run_orbit(spec, list(spec.START), 0, list(range(0, min(120, getattr(spec, "ORBIT_KMAX", 120)) + 1)))
        seeds = [[int(x) for x in ln[2:].split("|")[1].split()] for ln in lines if ln.startswith("O ")]
        gen = getattr(spec, "gen", None)
        states = gen(rng, nfuzz, seeds) if gen else default_gen(spec, rng, nfuzz, seeds)
        lines = lean(spec, "\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 1000000 in\n#eval show Lean.MetaM Unit from unsafe do\n  let xs ← readInputs INPUTS\n  Fz.tests xs\n", inputs=states)
    raw = Raw(getattr(spec, "RAW_TNF", spec.MACHINE))
    c = dict(tested=0, inside=0, inside_ok=0, inside_halt=0, inside_out=0, outside=0, outside_agree=0,
             outside_differ=0, outside_out=0, big=0, mismatches=[], unconfirmed=[])
    for ln in lines:
        if not ln.startswith("T |"):
            if ln.strip():
                c["other_lines"] = c.get("other_lines", 0) + 1
                log("   not a test line: " + ln[:200])
            continue
        f = [x.strip() for x in ln.split("|")]
        xs, dom = f[1], f[2] == "1"
        f[3] = expand(f[3], cap)
        if len(f) > 6:
            f[6] = expand(f[6], cap)
        if f[3] is None or (len(f) > 6 and f[6] is None):
            c["big"] += 1
            continue
        c["tested"] += 1
        raw.set(f[3])
        kind = f[4]
        if kind == "out":
            c["inside_out" if dom else "outside_out"] += 1  # no claim to test
            continue
        if kind == "halt":
            ans, n, tot = raw.ask(f"H {per_budget}")
            good = ans == "halt"
        else:
            ans, n, tot = raw.ask(f"T 1 {f[6]} {per_budget}")
            good = ans == "ok"
            want = int(f[7])
            if good and want:  # the lemma also gives the number of steps
                c["costs"] = c.get("costs", 0) + 1
                if n != want and dom:
                    c["mismatches"].append(f"state {xs}: {n} raw steps to the next state, the lemma says {want}")
        if dom:
            c["inside"] += 1
            if good:
                c["inside_halt" if kind == "halt" else "inside_ok"] += 1
            elif ans == "budget":
                c["unconfirmed"].append(f"state {xs}: map says {kind} {f[5] if kind == 'ok' else ''}; raw run not there after {n} steps")
            else:
                c["mismatches"].append(f"state {xs}: map says {kind} {f[5] if kind == 'ok' else ''}; raw run: {ans} after {n} steps")
        else:
            c["outside"] += 1
            c["outside_agree" if good else "outside_differ"] += 1
    raw.close()
    return c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("specs", nargs="+")
    ap.add_argument("--budget", type=float, default=1e9)
    ap.add_argument("--dense", type=int, default=300)
    ap.add_argument("--fuzz", type=int, default=600)
    ap.add_argument("--per", type=float, default=2e7)
    ap.add_argument("--seed", type=int, default=21)
    ap.add_argument("--cap", type=int, default=4000000)
    ap.add_argument("--json")
    a = ap.parse_args()
    results = {}
    for path in a.specs:
        spec = load(path)
        t0 = time.time()
        log = lambda s: print(s, file=sys.stderr, flush=True)
        r = dict(machine=spec.MACHINE, theorem=spec.THEOREM, spec=os.path.basename(path))
        try:
            if not getattr(spec, "NO_ORBIT", False):
                r["orbit"] = orbit_test(spec, int(a.budget), a.dense, a.cap, log)
            if a.fuzz and not getattr(spec, "NO_FUZZ", False):
                r["fuzz"] = fuzz_test(spec, a.fuzz, a.seed, int(a.per), a.cap, log)
        except Exception as e:  # a spec that does not build or run is reported, not skipped silently
            import traceback; traceback.print_exc()
            r["error"] = str(e)[-1500:]
        r["seconds"] = round(time.time() - t0)
        results[spec.MACHINE] = r
        o, f = r.get("orbit"), r.get("fuzz")
        print(spec.MACHINE)
        if "error" in r:
            print("   ERROR", r["error"])
        if o:
            print(f"   orbit: {o['matched']} states matched to map step {o['last_k']}, {o['raw_steps']} raw steps; end: {o['end']}"
                  + (f" (last match at raw step {o['last_raw']}, then {o['wait']} steps without reaching map step {o['seeking_k']};"
                     f" longest earlier wait {o['max_gap']})" if "wait" in o and "last_raw" in o else "")
                  + (f"; {o['mismatch']}" if o["mismatch"] else ""))
        if f:
            print(f"   fuzz: {f['inside']} states inside the lemma ({f['inside_ok']} steps and {f['inside_halt']} halts confirmed, "
                  f"{len(f['mismatches'])} mismatches, {len(f['unconfirmed'])} unconfirmed); outside: {f['outside_agree']} agree, "
                  f"{f['outside_differ']} differ, {f['outside_out'] + f['inside_out']} undefined; {f['big']} too big"
                  + (f"; step counts compared on {f['costs']}" if f.get("costs") else ""))
            for m in (f["mismatches"] + f["unconfirmed"])[:6]:
                print("      ", m)
        sys.stdout.flush()
        if a.json:
            old = json.load(open(a.json)) if os.path.exists(a.json) else {}
            old.update(results)
            json.dump(old, open(a.json, "w"), indent=1)


if __name__ == "__main__":
    main()
