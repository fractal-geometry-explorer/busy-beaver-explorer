import Engine

/-!
# 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA: running the macro engine

`lean --run EngineRun.lean N [STATE]` (with `LEAN_PATH` as `tools/lean/check.sh` sets it: the Lean library, `tools/lean/out`
and this folder's `out`) makes `N` moves of the engine of `Engine.lean` from the empty tape (in state A, or in `STATE`: B and D are the runs of the two same-table holdouts of
`Siblings.lean`) and prints the size of the
tape it stands on.  Nothing here is part of a proof; the axioms of `halts_iff` are printed when the file is checked.
-/

open H164391

#print axioms halts_iff

/-- The number of cells a list of items stands for. -/
def sizeItems (xs : List Item) : Nat :=
  xs.foldl (fun a it => a + match it with
    | .bits w => w.length
    | .run kd n k => (word kd n).length * k) 0

def loop : Nat → Node → Option Node
  | 0, n => some n
  | k + 1, n =>
    match F n with
    | none => none
    | some m => loop k m

def main (args : List String) : IO Unit := do
  let N := args.head!.toNat!
  let q : St := match args.tail.head? with
    | some "B" => .B
    | some "C" => .C
    | some "D" => .D
    | some "E" => .E
    | some "F" => .F
    | _ => .A
  match loop N ⟨[], [], q⟩ with
  | none => IO.println "the engine stopped: the machine halts"
  | some n =>
    let c := sizeItems n.L + sizeItems n.R
    IO.println s!"moves {N}  cells {c}  (2^{c.log2})  items {n.L.length} + {n.R.length}"
