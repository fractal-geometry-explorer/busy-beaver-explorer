import GroupSound

/-! # 1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---: how close the runs come to a halt (a measurement, not a proof)

A program that follows `next` from blank tape in state A, B or C and prints, for each stretch of moves, how many markers
were born, how long the shortest run beside a new marker was, how often two markers met (the wall `1 1`), the least
reservoir left then, and whether a wall `1 1` was ever frozen at a birth, which is the known first stage of a halt
(README, "How a halt happens").  Not part of `check.sh`.  To run it after `check_far.sh`, in this folder:

    export LEAN_PATH=$LEANLIB:../../../tools/lean/out:out
    lean WallCensus.lean -c census.c && leanc -O3 -o census census.c out/native/*.o && ./census A 3276800 -/

open H162730

structure Tally where
  births : Nat := 0
  short : Option Nat := none
  walls : Nat := 0
  least : Option Nat := none
  frozen : Nat := 0

def omin (a : Option Nat) (b : Nat) : Option Nat := some (match a with | none => b | some a => min a b)
def olog (a : Option Nat) : String := match a with | none => "-" | some a => s!"2^{a.log2}"

def hasPair : List It → Bool
  | .b true :: .b true :: _ => true
  | _ :: l => hasPair l
  | [] => false

partial def census (n lim mark : Nat) (l : List It) (s : Tally) : IO Unit := do
  let (mark, s) ← if n ≥ mark then do
      IO.println s!"to move {n}: births {s.births}, shortest run beside one {olog s.short}, walls 1 1: {s.walls}, least reservoir then {olog s.least}, frozen: {s.frozen}"
      pure (mark * 2, ({} : Tally))
    else pure (mark, s)
  if n ≥ lim then return ()
  let s := match l with
    | .t _ :: .b true :: .t a :: r =>
      {s with births := s.births + 1, short := omin s.short a, frozen := s.frozen + if hasPair r then 1 else 0}
    | .t c :: .m _ _ :: .t _ :: .b true :: .b true :: _ | .t c :: .m _ _ :: .b true :: .b true :: _ =>
      {s with walls := s.walls + 1, least := omin s.least c}
    | _ => s
  match next l with
  | some l' => census (n + 1) lim mark l' s
  | none => IO.println s!"no move at {n}"

def main (a : List String) : IO Unit := do
  let q := match a.head! with | "A" => St.A | "B" => St.B | _ => St.C
  match go 1000 [] q [] with
  | none => IO.println "no start"
  | some l => census 0 a[1]!.toNat! 100 l {}
