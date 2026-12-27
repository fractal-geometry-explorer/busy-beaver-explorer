import TM.MultiplierBlocks

/-!
# The run of the twins round by round, on blocks of digits

A program, not a proof (the moves it makes are the proved ones of `TM.MultiplierBlocks`).  `py/block_rounds.py` builds it and sums
up what it prints.

    rounds D|F ROUNDS   for each word that begins 011, the only ones on which a halt can start: the round, one more than the
                        largest k for which the stack takes 2^k visits (0 if it takes none), the binary logarithm of the
                        steps so far (a lower bound), and the stack, bottom first: `n` a block of n digits, `dn` a row of n `d`
-/

open TM.Multiplier

def shape (s : List Seg) : String :=
  String.intercalate " " (s.reverse.map fun | .dg L _ => s!"{L}" | .dd m => s!"d{m + 1}" | .q => "q")

def roomLog (T : Array (Nat × Nat)) (s : List Seg) : Nat :=
  if (visB T 1000000 1 s).isNone then 0 else 1 + largest (fun k => (visB T 1000000 (2 ^ k) s).isSome) 64 0 100000

partial def go (tw : Bool) (T : Array (Nat × Nat)) (R : Nat) (s : StB) (n r : Nat) : IO Unit := do
  match s.mode, s.word with
  | .rd, 1 :: 0 :: _ => IO.println s!"{r} {roomLog T s.stack} {n.log2} {shape s.stack}"
  | _, _ => pure ()
  if R ≤ r then return
  match nextB tw T 1000000 s with
  | none => IO.println s!"none {r}"
  | some (s', b) => go tw T R s' (n + b) (if s.mode == .vt && s.stack.isEmpty then r + 1 else r)

def main : List String → IO Unit
  | [m, r] => go (m == "D") (table (2 * r.toNat! + 200)) r.toNat! ⟨.rd, [.dg 1 0], [1, 1]⟩ 47 0
  | _ => IO.println "usage: rounds D|F ROUNDS"
