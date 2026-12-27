import Engine

/-!
# 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA: a long run of the macro engine

The compiled version of `EngineRun.lean`: `bigrun.sh` turns this file, `Engine.lean` and the library into a program.
`bigrun N P [STATE]` makes `N` moves of the engine from the empty tape and prints the size of the tape every `P` moves.
It also looks for the three events of `StepPairs.lean`: it stops at a cell step where state C reads a 0 and the cells
from the head on are neither `000` nor `0110`.  (The run rules pass such a 0 only on `0110`, `py/rulecheck.py`.)
Nothing here is part of a proof.
-/

open H164391

/-- The number of cells a list of items stands for. -/
def cells (xs : List Item) : Nat :=
  xs.foldl (fun a it => a + match it with
    | .bits w => w.length
    | .run kd n k => (word kd n).length * k) 0

/-- State C reads a 0 and the cells from the head on are neither `000` nor `0110`. -/
def event (n : Node) : Bool :=
  n.q == .C &&
    let (a, x) := pop n.R
    let (b, x) := pop x
    let (c, x) := pop x
    let (d, _) := pop x
    !a && !(!b && !c) && !(b && c && !d)

/-- The first 80 cells of a list of items. -/
def showCells (xs : List Item) : String :=
  let rec f : Nat → List Item → String
    | 0, _ => ""
    | k + 1, xs => (if (pop xs).1 then "1" else "0") ++ f k (pop xs).2
  f 80 xs

def showItems (xs : List Item) : String :=
  String.intercalate " " (xs.map fun
    | .bits w => if w.length > 40 && w.take 40 == List.replicate 40 true then
        s!"1^{(w.takeWhile id).length} " ++ String.ofList ((w.dropWhile id).map fun b => if b then '1' else '0')
      else String.ofList (w.map fun b => if b then '1' else '0')
    | .run .D n k => s!"D{n}^{k}"
    | .run .S n k => s!"S{n}^{k}"
    | .run .P n k => s!"PL{n}^{k}"
    | .run .Z _ k => s!"110^{k}")

partial def go (k N P : Nat) (n : Node) : IO Unit := do
  if k % P == 0 then
    IO.println s!"moves {k}  cells 2^{(cells n.L + cells n.R).log2}  items {n.L.length} + {n.R.length}"
    (← IO.getStdout).flush
  if event n then
    IO.println s!"event after {k} moves, cells 2^{(cells n.L + cells n.R).log2}"
    IO.println s!"  right: {showCells n.R}"
    IO.println s!"  left: {showItems (n.L.take 40)}"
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
