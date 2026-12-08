import Lean
import Fuel
set_option linter.unusedSimpArgs false

namespace H65140

theorem pw0 (a b : Nat) (h : b = a) : 2 ^ b = 2 ^ a := by rw [h]
theorem pw1 (a b : Nat) (h : b = a + 1) : 2 ^ b = 2 * 2 ^ a := by rw [h, Nat.pow_succ]; omega
theorem pw2 (a b : Nat) (h : b = a + 2) : 2 ^ b = 4 * 2 ^ a := by rw [h, Nat.pow_succ, Nat.pow_succ]; omega
theorem pw3 (a b : Nat) (h : b = a + 3) : 2 ^ b = 8 * 2 ^ a := by rw [h, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; omega
theorem vh0 (a b : Nat) (Y : List Nat) (h : b = a) : vh b Y = vh a Y := by rw [h]
theorem lw0 (a b : Nat) (Y : List Nat) (h : b = a) : lowv b Y = lowv a Y := by rw [h]
theorem vh_dbl : ∀ (Y : List Nat) (a : Nat), 1 ≤ a → vh (a + 1) Y = 2 * vh a Y
  | [], a, ha => by
    simp only [vh]
    rw [show a + 1 - 1 = (a - 1) + 1 by omega, Nat.pow_succ]; omega
  | g :: Y, a, ha => by
    simp only [vh]
    rw [show a + 1 + (g + 2) / 3 = (a + (g + 2) / 3) + 1 by omega, vh_dbl Y _ (by omega),
      show a + 1 - 1 = (a - 1) + 1 by omega, Nat.pow_succ]; omega
theorem vh1 (a b : Nat) (Y : List Nat) (h : b = a + 1) (ha : 1 ≤ a) : vh b Y = 2 * vh a Y := by
  rw [h, vh_dbl Y a ha]
theorem vh2 (a b : Nat) (Y : List Nat) (h : b = a + 2) (ha : 1 ≤ a) : vh b Y = 4 * vh a Y := by
  rw [h, show a + 2 = (a + 1) + 1 by omega, vh_dbl Y _ (by omega), vh_dbl Y a ha]; omega
theorem vh3 (a b : Nat) (Y : List Nat) (h : b = a + 3) (ha : 1 ≤ a) : vh b Y = 8 * vh a Y := by
  rw [h, show a + 3 = (a + 2) + 1 by omega, vh_dbl Y _ (by omega), vh2 a (a + 2) Y rfl ha]; omega
theorem kn0e (a b : Nat) (Y : List Nat) (h : b = a) : knext b Y = knext a Y := by rw [h]

open Lean Meta Elab Tactic in
/- Is `e` the numeral 2? -/
def isTwo (e : Lean.Expr) : Bool :=
  (e.isAppOfArity ``OfNat.ofNat 3 && e.getArg! 1 == mkRawNatLit 2) || e == mkRawNatLit 2

open Lean Meta Elab Tactic in
partial def collect (e : Lean.Expr) (acc : Array Lean.Expr) : Array Lean.Expr :=
  let acc := if (e.isAppOfArity ``HPow.hPow 6 && isTwo (e.getArg! 4)) || e.isAppOfArity ``vh 2 ||
      e.isAppOfArity ``lowv 2 || e.isAppOfArity ``knext 2 then
    (if acc.contains e then acc else acc.push e) else acc
  match e with
  | Lean.Expr.app f a => collect a (collect f acc)
  | Lean.Expr.lam _ t b _ => collect b (collect t acc)
  | Lean.Expr.forallE _ t b _ => collect b (collect t acc)
  | Lean.Expr.mdata _ b => collect b acc
  | Lean.Expr.letE _ t v b _ => collect b (collect v (collect t acc))
  | _ => acc

open Lean Meta Elab Tactic in
def tryOmega (ty : Lean.Expr) (useHyps : Bool := false) : TacticM (Option Lean.Expr) := do
  let mv ← mkFreshExprMVar ty
  try
    let mut g := mv.mvarId!
    if !useHyps then
      -- an identity between exponents needs no hypothesis: omega on the bare goal is much faster, and so is
      -- the kernel check of its proof
      for d in (← getLCtx) do
        if !d.isImplementationDetail && (← isProp d.type) then
          g ← g.tryClear d.fvarId
    let gs ← Tactic.run g (evalTactic (← `(tactic| omega)))
    if gs.isEmpty then return some (← instantiateMVars mv) else return none
  catch _ => return none

/- Add the facts that relate powers of two whose exponents differ by at most 3, and identify the values of the
counter functions (`vh`, `lowv`, `knext`) whose first arguments are equal, on equal lists. -/
open Lean Meta Elab Tactic in
elab "pow_facts" : tactic => withMainContext do
  let goal ← getMainGoal
  let mut atoms : Array Lean.Expr := #[]
  for d in (← getLCtx) do
    if !d.isImplementationDetail then atoms := collect (← instantiateMVars d.type) atoms
  atoms := collect (← instantiateMVars (← goal.getType)) atoms
  let pows := atoms.filter (fun e => e.isAppOfArity ``HPow.hPow 6)
  let mut facts : Array (Lean.Expr × Lean.Expr) := #[]
  let nat := mkConst ``Nat
  for i in [0:pows.size] do
    for j in [0:pows.size] do
      if i != j then
        let a := pows[i]!.getArg! 5
        let b := pows[j]!.getArg! 5
        for (k, nm) in [(1, ``pw1), (2, ``pw2), (3, ``pw3)] do
          let ty ← mkEq b (← mkAppM ``HAdd.hAdd #[a, mkNatLit k])
          if let some pf ← tryOmega ty then
            facts := facts.push (← mkAppM nm #[a, b, pf], ← inferType (← mkAppM nm #[a, b, pf]))
        if i < j then
          if let some pf ← tryOmega (← mkEq b a) then
            let p ← mkAppM ``pw0 #[a, b, pf]
            facts := facts.push (p, ← inferType p)
  for (fn, nm) in [(``vh, ``vh0), (``lowv, ``lw0), (``knext, ``kn0e)] do
    let vs := atoms.filter (fun e => e.isAppOfArity fn 2)
    for i in [0:vs.size] do
      for j in [i+1:vs.size] do
        let a := vs[i]!.getArg! 0
        let b := vs[j]!.getArg! 0
        let Y := vs[i]!.getArg! 1
        if Y == vs[j]!.getArg! 1 then
          if let some pf ← tryOmega (← mkEq b a) then
            let p ← mkAppM nm #[a, b, Y, pf]
            facts := facts.push (p, ← inferType p)
  -- vh on equal lists with first arguments 1 to 3 apart
  let vs := atoms.filter (fun e => e.isAppOfArity ``vh 2)
  for i in [0:vs.size] do
    for j in [0:vs.size] do
      if i != j && vs[i]!.getArg! 1 == vs[j]!.getArg! 1 then
        let a := vs[i]!.getArg! 0
        let b := vs[j]!.getArg! 0
        let Y := vs[i]!.getArg! 1
        if let some ha ← tryOmega (← mkAppM ``LE.le #[mkNatLit 1, a]) true then
          for (k, nm) in [(1, ``vh1), (2, ``vh2), (3, ``vh3)] do
            if let some pf ← tryOmega (← mkEq b (← mkAppM ``HAdd.hAdd #[a, mkNatLit k])) then
              let p ← mkAppM nm #[a, b, Y, pf, ha]
              facts := facts.push (p, ← inferType p)
  let _ := nat
  let mut g := goal
  for (p, t) in facts do
    let g' ← g.assert `pf t p
    let (_, g'') ← g'.intro1P
    g := g''
  replaceMainGoal [g]

example (s : Nat) (Y : List Nat) (h : vh (2 * s + 3) Y + 2 ^ (2 * s + 1) ≤ 10) :
    vh (s + s + 3) Y + 2 ^ (s + s + 2) ≤ 10 + 2 ^ (2 * s + 1) := by
  pow_facts
  omega

end H65140
