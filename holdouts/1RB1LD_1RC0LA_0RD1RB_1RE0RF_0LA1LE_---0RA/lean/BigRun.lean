import Engine

/-!
# 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA: a long run of the macro engine

The compiled version of `EngineRun.lean`: `bigrun.sh` turns this file, `Engine.lean` and the library into a program.
`bigrun N P [STATE]` makes `N` moves of the engine from the empty tape and prints the size of the tape every `P` moves.
Nothing here is part of a proof.
-/

open H164391

/-- The number of cells a list of items stands for. -/
def cells (xs : List Item) : Nat :=
  xs.foldl (fun a it => a + match it with
    | .bits w => w.length
    | .run kd n k => (word kd n).length * k) 0

partial def go (k N P : Nat) (n : Node) : IO Unit := do
  if k % P == 0 then
    IO.println s!"moves {k}  cells 2^{(cells n.L + cells n.R).log2}  items {n.L.length} + {n.R.length}"
    (← IO.getStdout).flush
  if k == N then return
  match F n with
  | none => IO.println s!"the engine stopped after {k} moves: the machine halts"
  | some m => go (k + 1) N P m

def main (args : List String) : IO Unit := do
  let q : St := match args[2]? with
    | some "B" => .B
    | some "D" => .D
    | _ => .A
  go 0 args[0]!.toNat! args[1]!.toNat! ⟨[], [], q⟩
