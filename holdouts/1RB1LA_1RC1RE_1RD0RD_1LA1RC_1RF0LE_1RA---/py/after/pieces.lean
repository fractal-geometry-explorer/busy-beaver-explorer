import Pieces

/-!
Strings made of the machine's own pieces.  Needs the .olean files of `lean/check.sh` in LEAN_PATH; compiled code is much faster (6 pieces take 5 minutes).

    lean --run pieces.lean rows 4   -- every string with 0 to 3 pieces: how the stock behind it is used up
    lean --run pieces.lean runs     -- the programs of the strings with at most one piece, input of piece_runs.py
-/

namespace H60438

open TM TM.MR

/-- `startP` (StockLife.lean) with more ways to cross the stock. -/
def startW : Nat → List Bool → List LOp
  | 0, _ => []
  | n + 1, S => if S = BL 0 ∨ S = botB then [] else
    match (quietOf S).orElse fun _ => (List.range 7).findSome? fun a => farOf a S with
    | some (o, D) => o :: startW n D
    | none => []

def pieces : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (pieces n).flatMap fun z => [x4 ++ z, x6 ++ z]

def pStarts : List (String × List Bool) := [("K4", wayK4.start), ("K6", wayK6.start), ("I4", wayI4.start), ("I6", wayI6.start)]
def pEnds : List (String × List Bool) := [("litP", litP), ("litR", litR)]

/-- What becomes of the stock that S makes. -/
def fate (S : List Bool) : String :=
  let P := planOf 3000 S
  let C := match P.fin with | .turn _ _ _ _ C => some C | .more S' => (end2Of S').map (·.C) | .calm => none
  match C with
  | none => "no stock"
  | some C => match lprog (startW 500 C) C 100000 with
    | some (X, _) => if X = BL 0 then "11 words for 2 digits" else if X = botB then "27 words for 4 digits" else "not known"
    | none => "not known"

def rowsOf (N : Nat) : IO Unit := do
  for n in List.range N do
    for (e, b) in pEnds do
      let mut m : List (String × Nat) := []
      for z in pieces n do
        for (_, s) in pStarts do
          let k := fate (s ++ z ++ b)
          m := if m.any (·.1 == k) then m.map (fun p => if p.1 == k then (p.1, p.2 + 1) else p) else m ++ [(k, 1)]
      IO.println s!"{n} pieces, {e}: {m}"

/-! The programs as JSON -/

def js {α : Type} (f : α → String) (l : List α) : String := "[" ++ ",".intercalate (l.map f) ++ "]"
def jb (l : List Bool) : String := "\"" ++ String.ofList (l.map fun b => if b then '1' else '0') ++ "\""
def jop : Op → String
  | .go as b => s!"[\"g\",{as},{b}]"
  | .lev k M => s!"[\"l\",{k},{jb M.m0},{jb M.m1},{jb M.m2},{jb M.m3}]"
  | .ink k I => s!"[\"i\",{k},{jb I}]"
def jl : LOp → String
  | .run p a D b => s!"[\"r\",{js jop p},{a},{jb D},{b}]"
  | .far a Y ks D => s!"[\"f\",{a},{jb Y},{ks},{jb D}]"

def runsOf : IO Unit := do
  for (sn, s) in pStarts.take 2 do
    for (e, b) in pEnds do
      for (z, zn) in [([], ""), (x4, "x4"), (x6, "x6")] do
        let P := planOf 3000 (s ++ z ++ b)
        match P.fin with
        | .turn as r F j C => IO.println s!"[\"{sn}\",\"{zn}\",\"{e}\",{js jop P.prog},{as},{jb r},{jb F},{j},{jb C},{js jl (startW 500 C)}]"
        | _ => throw (IO.userError "no stock")

end H60438

def main : List String → IO Unit
  | ["rows", n] => H60438.rowsOf n.toNat!
  | _ => H60438.runsOf
