#!/usr/bin/env python3
"""rules.py DIR [--per N] [--json OUT]   fuzz every rule lemma of a machine's Lean folder against the raw table

For the entries whose halts-iff has no map to run (one-direction invariants, Coq-side reductions): Lean lists
every theorem of the folder's modules whose statement, after its binders, is a run of a transition table,

    steps n c = some c'        ∃ n, ... steps n c = some c' ...        TM.Plus δ c c'        TM.Star δ c c'

fills the binders with random values (numbers, cells, tapes `app w blank`, truth values; a hypothesis is
evaluated with `decide` and the draw repeated until it holds), reads both configurations from the terms, and
the C checker runs the table from `c` and must be at `c'` after exactly `n` steps (or within the budget when
the statement only says that some `n` exists).  The table is read from the term `δ` itself, so lemmas about a
twin or a mirrored table are run on that table.
"""
import argparse, collections, json, os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import fuzz  # noqa: E402
leanrun = fuzz.leanrun

LEAN = r"""
namespace Fz
open Lean Meta

/-- the table `δ` in the standard text form, read from its values -/
unsafe def tnf (δ : Expr) : MetaM String := do
  let ty ← whnf (← inferType δ)
  let st ← whnf ty.bindingDomain!
  let .const stName _ := st.getAppFn | throwError "table: state type {st}"
  let .inductInfo iv ← getConstInfo stName | throwError "table: {stName} is not an inductive type"
  let mut parts : Array String := #[]
  for c in iv.ctors do
    let mut s := ""
    for b in [false, true] do
      let e ← whnf (mkApp2 δ (mkConst c) (toExpr b))
      if e.isAppOf ``Option.none then s := s ++ "---"
      else
        let p ← whnf e.appArg!
        let w ← whnf (p.getArg! 2)
        let rest ← whnf (p.getArg! 3)
        let d ← whnf (rest.getArg! 2)
        let q ← whnf (rest.getArg! 3)
        s := s ++ (if w.isConstOf ``Bool.true then "1" else "0") ++ d.constName!.getString! ++ q.constName!.getString!
    parts := parts.push s
  return "_".intercalate parts.toList

def rnd (hi : Nat) : IO Nat := do
  -- mostly small, sometimes larger
  let k ← IO.rand 0 9
  if k < 6 then IO.rand 0 (min hi 6) else if k < 9 then IO.rand 0 hi else IO.rand 0 (3 * hi)

def rndWord (len : Nat) : IO (List Bool) := do
  let n ← IO.rand 0 len
  let mut w := []
  for _ in [0:n] do
    w := ((← IO.rand 0 1) == 1) :: w
  return w

def showWord (w : List Bool) : String := "[" ++ String.ofList (w.map fun b => if b then '1' else '0') ++ "]"

inductive Inst where
  | ok (concl : Expr) (desc : String)
  | retry
  | skip (why : String)

/-- a random value of a binder type the fuzzer knows, with its description -/
unsafe def draw (d : Expr) (hi : Nat) : MetaM (Option (Expr × String)) := do
  let dn ← whnfR d
  if dn.isConstOf ``Nat then
    let n ← rnd hi
    return some (mkNatLit n, toString n)
  if dn.isConstOf ``Bool then
    let b := (← IO.rand 0 1) == 1
    return some (toExpr b, toString b)
  if dn.isAppOfArity ``List 1 && (dn.appArg!).isConstOf ``Bool then
    let w ← rndWord 6
    return some (toExpr w, showWord w)
  if dn.isAppOfArity ``List 1 && (dn.appArg!).isConstOf ``Nat then
    let n ← IO.rand 0 4
    let mut xs : List Nat := []
    for _ in [0:n] do
      xs := (← rnd hi) :: xs
    return some (toExpr xs, toString xs)
  if dn.isForall && dn.bindingDomain!.isConstOf ``Nat && dn.bindingBody!.isConstOf ``Bool then
    let w ← rndWord 7
    return some (← mkAppM ``TM.app #[toExpr w, mkConst ``TM.blank], showWord w ++ "0^inf")
  return none

/-- The statement with its binders filled.  Data binders get random values.  A hypothesis `lhs = rhs` whose right
side still has unfilled binders is solved: the left side is computed and the binders are read off it (so
`h : next s = some s'` fills `s'` with the map's value); any other hypothesis is evaluated with `decide`, and
`retry` asks for another draw when it fails. -/
unsafe def inst (ty : Expr) (hi : Nat) : MetaM Inst := do
  let (xs, _, concl) ← forallMetaTelescope ty
  let mut desc := ""
  let fill (x : Expr) : MetaM (Option String) := do
    if (← instantiateMVars x).isMVar then
      match ← draw (← instantiateMVars (← inferType x)) hi with
      | some (v, t) => x.mvarId!.assign v; return some t
      | none => return none
    else return some ""
  for x in xs do
    let d ← instantiateMVars (← inferType x)
    unless (← isProp d) do continue
    let mut solved := false
    if d.isAppOfArity ``Eq 3 then
      -- fill what the left side needs, then read the right side off its value
      for y in xs do
        if (← instantiateMVars y).isMVar && !(← isProp (← inferType y)) && ((d.getArg! 1).find? (· == y)).isSome then
          if (← fill y).isNone then return .skip "a binder of a type the fuzzer does not fill"
      let rhs ← instantiateMVars (d.getArg! 2)
      if rhs.hasExprMVar then
        let lhs ← instantiateMVars (d.getArg! 1)
        let v ← withTransparency .all <| reduce lhs (skipProofs := true) (skipTypes := true)
        if ← isDefEq rhs v then solved := true else return .retry
    unless solved do
      let d ← instantiateMVars d
      for y in xs do
        if (← instantiateMVars y).isMVar && !(← isProp (← inferType y)) && (d.find? (· == y)).isSome then
          if (← fill y).isNone then return .skip "a binder of a type the fuzzer does not fill"
      let d ← instantiateMVars d
      if d.hasExprMVar then return .skip "a hypothesis with a binder the fuzzer cannot fill"
      let holds ← try
          let dec ← mkDecide d
          pure (some (← evalExpr Bool (mkConst ``Bool) dec))
        catch _ => pure none
      -- an equation between values of a type without decidable equality: compare the computed values
      let holds ← match holds with
        | some b => pure (some b)
        | none =>
          if d.isAppOfArity ``Eq 3 then
            try
              let l ← withTransparency .all <| reduce (d.getArg! 1) (skipProofs := true) (skipTypes := true)
              let r ← withTransparency .all <| reduce (d.getArg! 2) (skipProofs := true) (skipTypes := true)
              pure (some (← isDefEq l r))
            catch _ => pure none
          else pure none
      match holds with
      | none => return .skip "a hypothesis is not decidable by evaluation"
      | some false => return .retry
      | some true => pure ()
    x.mvarId!.assign (← mkSorry d false)
  for x in xs do
    unless (← isProp (← instantiateMVars (← inferType x))) do
      if (← fill x).isNone then return .skip "a binder of a type the fuzzer does not fill"
      let v ← instantiateMVars x
      let nm ← x.mvarId!.getTag
      let t := toString (← ppExpr v)
      desc := desc ++ s!" {nm}={if t.length > 40 then (t.take 40).toString ++ ".." else t}"
  return .ok (← instantiateMVars concl) (desc.replace "\n" " " |>.replace "|" "/")

structure Run where
  δ : Expr
  c : Expr
  c' : Expr
  n : Option Expr   -- the exact step count, when the statement gives it
  min : Nat
  halt : Bool   -- the statement says that the run from `c` halts

partial def conjuncts (e : Expr) : List Expr :=
  if e.isAppOfArity ``And 2 then conjuncts (e.getArg! 0) ++ conjuncts (e.getArg! 1) else [e]

/-- `steps n c = some c'` -/
def asStepsEq (e : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  unless e.isAppOfArity ``Eq 3 do return none
  let lhs ← whnfR (e.getArg! 1)
  let rhs ← whnfR (e.getArg! 2)
  unless lhs.isAppOfArity ``TM.steps 4 && rhs.isAppOfArity ``Option.some 2 do return none
  return some (lhs.getArg! 1, lhs.getArg! 2, lhs.getArg! 3, rhs.appArg!)

partial def asRunCore (e : Expr) (depth : Nat) : MetaM (Option Run) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``TM.Halts 3 then return some ⟨e.getArg! 1, e.getArg! 2, e.getArg! 2, none, 0, true⟩
  if e.isAppOfArity `TM.Plus 4 then return some ⟨e.getArg! 1, e.getArg! 2, e.getArg! 3, none, 1, false⟩
  if e.isAppOfArity `TM.Star 4 then return some ⟨e.getArg! 1, e.getArg! 2, e.getArg! 3, none, 0, false⟩
  if let some (δ, n, c, c') ← asStepsEq e then return some ⟨δ, c, c', some n, 0, false⟩
  if e.isAppOfArity ``Exists 2 then
    let body := e.getArg! 1
    if body.isLambda then
      for p in conjuncts body.bindingBody! do
        if let some (δ, _, c, c') ← asStepsEq p then
          if !c.hasLooseBVars && !c'.hasLooseBVars && !δ.hasLooseBVars then return some ⟨δ, c, c', none, 0, false⟩
    return none
  -- a folder's own name for a run (`Reach c c'` and the like): unfold it
  if depth > 0 && !e.isAppOf ``Eq && !e.isAppOf ``And && !e.isAppOf ``Not then
    if let some e' ← unfoldDefinition? e then return ← asRunCore e'.headBeta (depth - 1)
  return none

def asRun (e : Expr) : MetaM (Option Run) := asRunCore e 3

unsafe def rules (mods : List Name) (per : Nat) (hi : Nat) (seed : Nat) : MetaM Unit := do
  IO.setRandSeed seed
  let env ← getEnv
  let mut thms : Array (Name × Expr) := #[]
  for (name, ci) in env.constants.map₁.toList do
    if let .thmInfo tv := ci then
      if let some idx := env.getModuleIdxFor? name then
        if mods.contains env.header.moduleNames[idx.toNat]! then
          thms := thms.push (name, tv.type)
  for (name, ty) in thms.qsort (fun a b => a.1.toString < b.1.toString) do
    -- only statements that end in a run are of interest: look at the conclusion first
    let isRun ← try
        let (_, _, concl) ← forallMetaTelescope ty
        pure (← asRun concl).isSome
      catch _ => pure false
    unless isRun do
      IO.println s!"N | {name}"
      continue
    let mut done := 0
    let mut tries := 0
    let mut note := ""
    while done < per && tries < 40 * per do
      tries := tries + 1
      let r ← try inst ty hi catch ex => pure (.skip s!"error: {← ex.toMessageData.toString}")
      match r with
      | .skip why => note := why; break
      | .retry => continue
      | .ok concl desc =>
        try
          match ← asRun concl with
          | none => note := "not a run statement"; break
          | some run =>
            let table ← tnf run.δ
            let a ← symCfg run.c
            let b ← if run.halt then pure "HALT" else symCfg run.c'
            let n ← match run.n with
              | some n => pure (toString (← evalNatE n))
              | none => pure "?"
            IO.println s!"R | {name} |{desc} | {table} | {a} | {b} | {n} | {run.min}"
            done := done + 1
        catch ex =>
          note := s!"error: {(← ex.toMessageData.toString).take 160}"
          break
    if done == 0 then
      IO.println s!"X | {name} | {if note == "" then "no draw satisfied the hypotheses" else note}"
end Fz
"""


def run_lean(d, mods, per, hi, seed, timeout=3000):
    """all modules in one Lean run; when two of them cannot be imported together (the same names twice), one run
    per module, each on that module's own theorems"""
    lines, rc = run_lean1(d, mods, mods, per, hi, seed, timeout)
    if lines is not None:
        return lines, rc
    out, rcs = [], 0
    for m in mods:
        l, rc = run_lean1(d, [m], [m], per, hi, seed, timeout)
        if l is None:
            raise RuntimeError(f"lean failed on module {m}")
        out += l
        rcs = rcs or rc
    return out, rcs


def run_lean1(d, mods, imports, per, hi, seed, timeout):
    names = "[" + ", ".join("`" + m for m in mods) + "]"
    src = ("".join(f"import {m}\n" for m in ["Lean"] + imports) + fuzz.DRIVER + LEAN
           + f"\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 1000000 in\n#eval show Lean.MetaM Unit from unsafe Fz.rules {names} {per} {hi} {seed}\n")
    path = [leanrun.LEANLIB, os.path.join(fuzz.ROOT, "tools", "lean", "out"), os.path.join(d, "out")]
    with tempfile.TemporaryDirectory() as td:
        f = os.path.join(td, "RuleTest.lean")
        open(f, "w").write(src)
        r = subprocess.run([leanrun.LEAN, f], capture_output=True, text=True, timeout=timeout,
                           env=dict(os.environ, LEAN_PATH=":".join(path)), cwd=d)
    if r.returncode != 0 and not any(x.startswith(("R |", "X |", "N |")) for x in r.stdout.splitlines()):
        if "environment already contains" in r.stdout + r.stderr and len(imports) > 1:
            return None, r.returncode
        if len(imports) == 1 and "environment already contains" not in r.stdout + r.stderr and "error" not in r.stdout:
            return [], r.returncode
        raise RuntimeError("lean failed:\n" + r.stdout[-2000:] + r.stderr[-2000:])
    return r.stdout.splitlines(), r.returncode


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("dir", help="a machine's lean folder, relative to the repository root")
    ap.add_argument("--per", type=int, default=12, help="instances per lemma")
    ap.add_argument("--hi", type=int, default=14, help="size of the random numbers")
    ap.add_argument("--seed", type=int, default=21)
    ap.add_argument("--budget", type=float, default=2e7, help="raw steps when the lemma gives no step count")
    ap.add_argument("--cap", type=int, default=4000000)
    ap.add_argument("--json")
    ap.add_argument("--control", action="store_true", help="negative control: run a table with one transition changed")
    a = ap.parse_args()
    d = os.path.join(fuzz.ROOT, a.dir)
    line = [l for l in open(os.path.join(d, "check.sh")).read().replace("\\\n", " ").splitlines() if "check.sh" in l and not l.startswith("#")][-1]
    mods = [w[:-5].replace("/", ".") for w in line.split() if w.endswith(".lean")]
    files = [w for w in line.split() if w.endswith(".lean")]
    b = subprocess.run(["bash", os.path.join(fuzz.ROOT, "tools/lean/check.sh"), d] + files, capture_output=True, text=True)
    if b.returncode != 0:
        raise RuntimeError("build failed:\n" + (b.stdout + b.stderr)[-2000:])
    lines, rc = run_lean(d, mods, a.per, a.hi, a.seed)
    raws, lem = {}, collections.OrderedDict()
    res = dict(dir=a.dir, modules=mods, lean_exit=rc, lemmas=0, instances=0, confirmed=0, exact=0, mismatches=[],
               unconfirmed=[], big=0, skipped=collections.Counter(), tables=collections.Counter())
    for ln in lines:
        f = [x.strip() for x in ln.split("|")]
        if f[0] == "N":
            res["other_theorems"] = res.get("other_theorems", 0) + 1
            continue
        if f[0] == "X":
            why = f[2]
            key = ("not a run statement" if why.startswith("not a run") else "hypothesis not decidable" if "not decidable" in why
                   else "binder type not filled" if "does not fill" in why or "cannot fill" in why else "no draw satisfied the hypotheses" if why.startswith("no draw")
                   else "error")
            res["skipped"][key] += 1
            res.setdefault("skip_detail", []).append(f"{f[1]}: {why}"[:200])
            if key == "error":
                res.setdefault("errors", []).append(f"{f[1]}: {why}"[:300])
            continue
        if f[0] != "R":
            continue
        name, desc, table, c0, c1, n, mn = f[1:8]
        halt = c1 == "HALT"
        c0, c1 = fuzz.expand(c0, a.cap), (c1 if halt else fuzz.expand(c1, a.cap))
        if c0 is None or c1 is None:
            res["big"] += 1
            continue
        if table not in raws:
            # the control writes the other symbol in the first transition
            raws[table] = fuzz.Raw(("0" if table[0] == "1" else "1") + table[1:] if a.control else table)
        raw = raws[table]
        lem[name] = lem.get(name, 0) + 1
        res["tables"][table] += 1
        res["instances"] += 1
        raw.set(c0)
        ans, steps, _ = raw.ask(f"H {int(a.budget)}" if halt else f"T {mn} {c1} {int(n) if n != '?' else int(a.budget)}")
        if halt and ans == "halt":
            res["confirmed"] += 1
            res["halts"] = res.get("halts", 0) + 1
        elif ans == "ok" and (n == "?" or steps == int(n)):
            res["confirmed"] += 1
            res["exact"] += n != "?"
        elif ans == "budget" and n == "?":
            res["unconfirmed"].append(f"{name}{' ' + desc if desc else ''}: not there after {steps} steps")
        else:
            res["mismatches"].append(f"{name}{' ' + desc if desc else ''}: the lemma says {n} steps to {f[5]}; raw run: {ans} after {steps}")
    for r in raws.values():
        r.close()
    res["lemmas"] = len(lem)
    res["lemma_instances"] = dict(lem)
    res["skipped"], res["tables"] = dict(res["skipped"]), dict(res["tables"])
    if a.json:
        json.dump(res, open(a.json, "w"), indent=1)
    print(a.dir)
    print(f"   {res['lemmas']} rule lemmas, {res['instances']} instances: {res['confirmed']} confirmed ({res['exact']} with the exact "
          f"step count), {len(res['mismatches'])} mismatches, {len(res['unconfirmed'])} unconfirmed, {res['big']} too big; "
          f"run lemmas not tested: {res['skipped']}; tables: {list(res['tables'])}")
    for m in (res["mismatches"] + res["unconfirmed"])[:8]:
        print("      ", m[:300])


if __name__ == "__main__":
    main()
