import FastPass

/-!
# The search for the rules of `LongBound.lean`

Not part of any proof: this program makes the fast run of `FastPass.lean` and looks for front parts of the list that come back
(Brent's cycle search, one anchor per size).  Each cycle is measured with an endless hole behind it, tested with `checkRule` and used from
then on.  It writes the rules as Lean source.  `check_long.sh find A|B LOG2 FILE` runs it with compiled code; A and B are the
two starts, LOG2 the wanted number of binary digits of the step bound.
-/

open H104106

/-- The front part `k` in front of `2^200` gaps 3 and an endless hole, run until it comes back: passes over the hole, gaps gained. -/
def cycleOf (rs : List Rule) (k : R) : Nat → S → Option (Nat × Nat)
  | 0, _ => none
  | n + 1, x =>
    let x' := leap rs true (2 ^ 300) x
    match strip k x'.2.1 with
    | some [(3, m)] => if m > 2 ^ 200 && x'.2.2 > 0 then some (x'.2.2, m - 2 ^ 200) else none
    | _ => if x'.2.2 > 2 ^ 290 then none else cycleOf rs k n x'

/-- A front part seen before: its size class, the list, when, how long it is kept, and the run of gaps 3 behind it. -/
structure Anchor where
  size : Nat
  k : R
  time : Nat
  keep : Nat
  behind : Nat

/-- Places where a run of gaps 3 is much longer than all runs in front of it: entries in front, size class, the run. -/
def cuts (L : R) : List (Nat × Nat × Nat) := Id.run do
  let mut m := 1
  let mut j := 0
  let mut out := []
  for (v, c) in L do
    if j ≥ 24 then break
    if v == 3 && j ≥ 3 && c > 50 * m then out := (j, Nat.log2 m / 4, c) :: out
    if v == 3 then m := max m c
    j := j + 1
  return out

/-- The rule for the front part `k`, seen again after `t` leaps. -/
def learn (rs : List Rule) (k : R) (t : Nat) : Option Rule := do
  if rs.any (·.k == k) then none
  let x : S := (0, k ++ [(3, 2 ^ 200)], 0)
  let (p, g) ← cycleOf rs k (2 * t + 10) x
  if (cycleOf rs k (2 * t / 3) x).isSome then none  -- a shorter cycle: it has its own rule
  let r : Rule := ⟨k, 2 * g + 64, p, g⟩
  if checkRule rs (4 * t + 100) r then some r else none

def source (r : Rule) : String := s!"  ⟨{r.k}, {r.M}, {r.p}, {r.g}⟩"

def main (args : List String) : IO Unit := do
  let start : R := if args[0]! == "B" then [] else [(1, 1)]
  let goal := args[1]!.toNat!
  let mut rs : List Rule := []
  let mut x : S := (0, start, 0)
  let mut anchors : List Anchor := []
  let mut n := 0
  let mut show_ := 100000
  while Nat.log2 x.1 < goal do
    x := leap rs false 0 x
    n := n + 1
    for (j, size, behind) in cuts x.2.1 do
      let k := x.2.1.take j
      let others := anchors.filter (·.size != size)
      match anchors.find? (·.size == size) with
      | none => anchors := ⟨size, k, n, 2, behind⟩ :: anchors
      | some a =>
        if a.k == k && behind > a.behind then
          match learn rs k (n - a.time) with
          | some r =>
            rs := r :: rs
            anchors := []
            IO.println s!"leap {n}: rule {rs.length}, {n - a.time} leaps, {r.p} passes over the rest, {r.g} gaps gained"
            IO.FS.writeFile args[2]! (",\n".intercalate (rs.map source) ++ "\n")
            break
          | none => anchors := ⟨size, k, n, a.keep, behind⟩ :: others
        else if n - a.time ≥ a.keep then anchors := ⟨size, k, n, 2 * a.keep, behind⟩ :: others
    if n ≥ show_ then
      show_ := show_ + show_ / 4
      IO.println s!"leap {n}: 2^{Nat.log2 x.1} steps, {x.2.1.length} entries"
      (← IO.getStdout).flush
  IO.println s!"2^{Nat.log2 x.1} steps after {n} leaps, {rs.length} rules"
