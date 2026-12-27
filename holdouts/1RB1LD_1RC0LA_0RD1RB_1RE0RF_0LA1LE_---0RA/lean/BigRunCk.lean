import Engine

/-!
# 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA: a long, resumable run of the macro engine

Like `BigRun.lean`, for the `longrun` tool: `bigrunck N STATE` makes up to `N` moves of the engine from the empty tape
in state `STATE` (A, B or D), resuming from `$LR_CKPT/state.txt` if it is there, and writes that file (by rename) every
few minutes and at the end. `$LR_CKPT/PROGRESS` holds the move count and the tape size. Nothing here is part of a proof:
that the engine follows the machine is `halts_iff_node` in `Engine.lean`; this program only runs `F`.
-/

open H164391

def cells (xs : List Item) : Nat :=
  xs.foldl (fun a it => a + match it with
    | .bits w => w.length
    | .run kd n k => (word kd n).length * k) 0

def kch : Kind → String | .D => "D" | .S => "S" | .P => "P" | .Z => "Z"
def chk : String → Kind | "S" => .S | "P" => .P | "Z" => .Z | _ => .D
def stch : St → String | .A => "A" | .B => "B" | .C => "C" | .D => "D" | .E => "E" | .F => "F"
def chst : String → St | "B" => .B | "C" => .C | "D" => .D | "E" => .E | "F" => .F | _ => .A

def enc (it : Item) : String := match it with
  | .bits w => "b " ++ String.ofList (w.map fun b => if b then '1' else '0') ++ "."
  | .run kd n k => s!"r {kch kd} {n} {k}"
def dec (s : String) : Item :=
  match s.splitOn " " with
  | ["b", w] => .bits ((w.dropEnd 1).toString.toList.map (· == '1'))
  | ["r", kd, n, k] => .run (chk kd) n.toNat! k.toNat!
  | _ => .bits []

def save (dir : String) (k : Nat) (n : Node) (stopped : Bool) : IO Unit := do
  let body := s!"moves {k}\nstopped {stopped}\nq {stch n.q}\nL {n.L.length}\n" ++
    String.intercalate "\n" (n.L.map enc) ++ s!"\nR {n.R.length}\n" ++ String.intercalate "\n" (n.R.map enc) ++ "\n"
  IO.FS.writeFile (dir ++ "/state.tmp") body
  IO.FS.rename (dir ++ "/state.tmp") (dir ++ "/state.txt")
  let prog := s!"moves {k}  cells 2^{(cells n.L + cells n.R).log2}  items {n.L.length} + {n.R.length}" ++
    (if stopped then "  ENGINE STOPPED" else "")
  IO.FS.writeFile (dir ++ "/PROGRESS.tmp") (prog ++ "\n")
  IO.FS.rename (dir ++ "/PROGRESS.tmp") (dir ++ "/PROGRESS")
  IO.println prog
  (← IO.getStdout).flush

def load (dir : String) (q : St) : IO (Nat × Node) := do
  let p := dir ++ "/state.txt"
  if !(← System.FilePath.pathExists p) then return (0, ⟨[], [], q⟩)
  let ls := ((← IO.FS.readFile p).splitOn "\n").toArray
  let k := (ls[0]!.drop 6).toString.toNat!
  let q := chst (ls[2]!.drop 2).toString
  let nl := (ls[3]!.drop 2).toString.toNat!
  let L := (List.range nl).map fun i => dec ls[4 + i]!
  let nr := (ls[4 + nl]!.drop 2).toString.toNat!
  let R := (List.range nr).map fun i => dec ls[5 + nl + i]!
  return (k, ⟨L, R, q⟩)

partial def go (dir : String) (k N : Nat) (last : Nat) (n : Node) : IO UInt32 := do
  if k == N then save dir k n false; return 0
  let now ← IO.monoMsNow
  let n0 := n
  if now - last > 240000 then save dir k n false
  let last := if now - last > 240000 then now else last
  match F n0 with
  | none => save dir k n0 true; IO.println s!"the engine stopped after {k} moves: the machine halts"; return 0
  | some m => go dir (k + 1) N last m

def main (args : List String) : IO UInt32 := do
  let dir := (← IO.getEnv "LR_CKPT").getD "."
  let (k, n) ← load dir (chst (args[1]?.getD "A"))
  IO.println s!"start at move {k}"
  go dir k args[0]!.toNat! (← IO.monoMsNow) n
