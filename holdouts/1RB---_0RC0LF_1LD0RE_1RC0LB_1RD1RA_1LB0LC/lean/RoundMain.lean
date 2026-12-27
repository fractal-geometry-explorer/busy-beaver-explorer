import RoundRun

/-! Runs `RoundRun.lean` from the empty tape: `lean --run RoundMain.lean GOAL [A|C|D]` stops at the first move that
reaches GOAL steps and prints the exact number of steps. Not part of a proof. Interpreted it makes about 10^8 steps in
6 s; compiled with `leanc` 10^10 in 16 s and 10^11 in 140 s. -/

open H29687 TM
def main (a : List String) : IO Unit := do
  let g := a.head!.toNat!
  let q : St := match a.tail.head? with | some "C" => .C | some "D" => .D | _ => .A
  match go g (10^12) (begin q) with
  | some s => IO.println s!"steps {s.n} left {s.L.length} touched {s.R.length} weight {s.wt}"
  | none => IO.println "halts"
