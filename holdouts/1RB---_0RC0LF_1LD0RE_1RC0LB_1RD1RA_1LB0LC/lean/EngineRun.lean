import Engine

/-!
# 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC: running the accelerated simulator

`lean --run EngineRun.lean N [STATE] [dump]` (with `LEAN_PATH` as `tools/lean/check.sh` sets it: the Lean library,
`tools/lean/out` and this folder's `out`) makes `N` moves of the run of `Engine.lean` from the empty tape, in state A
or in `STATE`, and prints how many of them were jumps, how many conveyor steps the jumps made and the size of the
tape. With `dump` it also prints the configuration after every jump, for comparison with a direct simulation
(`py/engine_check.py`). With `cycles` it prints the tape at every start of a cycle (the shape `startJ` reads), as
runs `word*count` from the head outwards, left side then right side. Nothing here is part of a proof; the axioms of `halts_iff` are printed when the file is
checked.
-/

open TM H29687

#print axioms halts_iff

def cells (s : Side) : Nat := s.foldl (fun a p => a + p.1.length * p.2) 0

def flat (s : Side) : String :=
  String.join (s.map fun p => String.join (List.replicate p.2 (String.ofList (p.1.map fun b => if b then '1' else '0'))))

def rle (s : Side) : String :=
  " ".intercalate (s.map fun p => String.ofList (p.1.map fun b => if b then '1' else '0') ++ "*" ++ toString p.2)

structure Stat where
  jumps : Nat := 0
  conv : Nat := 0
  best : Nat := 0

def stName : St → String
  | .A => "A" | .B => "B" | .C => "C" | .D => "D" | .E => "E" | .F => "F"

partial def loop (dump cyc : Bool) : Nat → RCfg St → Stat → IO (Option (RCfg St) × Stat)
  | 0, c, s => pure (some c, s)
  | k + 1, c, s => do
    if cyc && (startJ c).isSome then IO.println s!"S {k} | {rle c.l} | {rle c.r}"
    match jump c with
    | some (c', n) => do
      let s' : Stat := ⟨s.jumps + 1, s.conv + n, max s.best n⟩
      if dump then IO.println s!"J {s'.conv} {flat c'.l} {flat c'.r}"
      loop dump cyc k c' s'
    | none =>
      match moveP trans ws jump c with
      | none => pure (none, s)
      | some (c', _) => loop dump cyc k c' s

def main (args : List String) : IO Unit := do
  let N := args.head!.toNat!
  let q : St := match args.tail.head? with
    | some "B" => .B
    | some "C" => .C
    | some "D" => .D
    | some "E" => .E
    | some "F" => .F
    | _ => .A
  let dump := args.contains "dump"
  let (r, s) ← loop dump (args.contains "cycles") N ⟨[], [], q⟩ {}
  match r with
  | none => IO.println "the run stopped: the machine halts"
  | some c =>
    IO.println s!"moves {N}  jumps {s.jumps}  conveyor steps {s.conv}  longest chain {s.best}  cells {cells c.l + cells c.r}  runs {c.l.length} + {c.r.length}  state {stName c.st}"
