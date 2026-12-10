import TM.RSimCycle
open TM TM.RS

def parseTrans (s : String) : Fin 6 → Bool → Option (Bool × Dir × Fin 6) := fun q b =>
  let g := (s.splitOn "_")[q.val]!
  let t := (g.toList.drop (if b then 3 else 0)).take 3
  match t with
  | [w, d, n] =>
    if w == '-' then none else
    some (w == '1', if d == 'R' then .R else .L, ⟨(n.toNat - 65) % 6, Nat.mod_lt _ (by decide)⟩)
  | _ => none

def main (args : List String) : IO Unit := do
  let m := args[0]!
  let fuel := args[1]!.toNat!
  let δ := parseTrans m
  let r := runC δ fuel (init δ (0 : Fin 6))
  IO.println s!"{m} found={r.1.isSome} steps={r.2.n} samples={r.2.samples.size} nsym={r.2.nsym} jumps={r.2.njump} halted={r.2.halted} stuck={r.2.stuck}"
