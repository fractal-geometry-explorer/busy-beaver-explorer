import TM.RuleTable

/-!
# Reading a table of rules from text

A table of some thousand rules (`TM.RuleTable`) is written in a machine's folder as text: numbers with blanks between them, a list as
its length and then its items.  `readTab` turns it into a table and `lit%` turns a value found by compiled code into a term for
the kernel.  Nothing here has to be trusted: the theorems are about the term, and the kernel checks them.
-/

namespace TM
namespace RT

open Lean

deriving instance ToExpr for Op
deriving instance ToExpr for How
deriving instance ToExpr for Entry
deriving instance ToExpr for Tree
deriving instance ToExpr for Shape
deriving instance ToExpr for Sweep
deriving instance ToExpr for Tab

/-- Read from an array of numbers, from a place on. -/
abbrev Rd := StateM (Array Nat × Nat)

def num : Rd Nat := fun (a, i) => (a.getD i 0, (a, i + 1))
def bool : Rd Bool := return (← num) != 0
def many {α : Type} (r : Rd α) : Rd (List α) := do (List.range (← num)).mapM fun _ => r
def two : Rd (Nat × Nat) := return (← num, ← num)
def word : Rd (List Bool) := do let n ← num; return cells n (← num)
def item : Rd Item := return (← num, ← num, ← bool)
def op : Rd Op := do
  match ← num with
  | 0 => return .plain (← num)
  | 1 => return .fetchL
  | 2 => return .fetchR
  | 3 => return .sweep (← num)
  | 4 => return .packL 64 (← num) (← many (return (← word, ← many num)))
  | _ => return .packR 64 (← num) (← many (return (← word, ← many num)))

def how : Rd How := do
  match ← num with
  | 0 => return .base (← many op)
  | _ => return .chain (← many do
      let i ← num
      match ← many num with
      | [] => return (i, none)
      | j => return (i, some j))

def entry : Rd Entry :=
  return { src := ← num, eL := ← bool, eR := ← bool, F := ← many two, dst := ← num, G := ← many (many num), st := ← many num,
           D := ← many two, how := ← how }

variable {Q : Type} (st : Nat → Q)

def sweep : Rd (Sweep Q) :=
  return { right := ← bool, q := st (← num), w := ← word, u := ← word, P := ← num, v := ← word, m := ← num, st := ← num }

def shape : Rd (Shape Q) := return { q := st (← num), L := ← many item, R := ← many item }

/-- The items number `lo, …, hi - 1` as a tree. -/
def treeOf {α : Type} (d : α) (a : Array α) : Nat → Nat → Nat → Tree α
  | 0, lo, _ => .leaf (a.getD lo d)
  | f + 1, lo, hi =>
    if hi ≤ lo + 1 then .leaf (a.getD lo d)
    else let m := (lo + hi) / 2; .node m (treeOf d a f lo m) (treeOf d a f m hi)

def tree {α : Type} (d : α) (r : Rd α) : Rd (Tree α) := do
  let a := (← many r).toArray
  return treeOf d a 64 0 a.size

/-- The table; `st i` is the state number `i`. -/
def readTab (s : String) : Tab Q :=
  let a := (s.splitToList (·.isWhitespace)).filterMap String.toNat? |>.toArray
  let r : Rd (Tab Q) := do
    let small ← num
    let sw ← many (sweep st)
    let shp ← tree ⟨st 0, [], []⟩ (shape st)
    let es := (← many entry).toArray
    return { sw, shp, tbl := treeOf default es 64 0 es.size, cand := ← tree [] (many num), N := es.size, small }
  (r (a, 0)).1

/-- The state after `n` uses of rules. -/
def Tab.after [DecidableEq Q] (T : Tab Q) (n : Nat) : St := Id.run do
  let mut s := T.start
  for _ in [0:n] do
    s := (T.next s).getD s
  return s

open Lean Elab Term Meta in
/-- `lit% v`: the value of `v`, found by compiled code, as a term with plain numerals. -/
elab "lit% " v:term : term <= ty => do
  let e ← elabTermEnsuringType (← `(Lean.toExpr (α := $(← exprToSyntax ty)) $v)) (mkConst ``Expr)
  synthesizeSyntheticMVarsNoPostponing
  let r ← unsafe evalExpr Expr (mkConst ``Expr) (← instantiateMVars e)
  return r.replace fun
    | .app (.app (.app (.const ``OfNat.ofNat _) _) n) _ => some n
    | _ => none

end RT
end TM
