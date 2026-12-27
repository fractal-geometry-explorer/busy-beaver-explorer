import TM.DfaPair

/-!
A test of `TM/DfaPair.lean`: the four-state machine 1RB0RA_1RA1RC_0LB0RC_1RA--- never halts.  Both automata remember
the last three cells, and the closed set (256 of 1,024 abstract configurations) is computed and checked here.
-/

namespace Test.DfaPair

open TM TM.DfaPair

inductive St where
  | A | B | C | D
  deriving DecidableEq

def trans : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .R, .A)
  | .B, false => some (true, .R, .A)
  | .B, true => some (true, .R, .C)
  | .C, false => some (false, .L, .B)
  | .C, true => some (false, .R, .C)
  | .D, false => some (true, .R, .A)
  | .D, true => none

/-- The last `k` cells as a number, as an automaton. -/
def window (k : Nat) : Dfa := ⟨2 ^ k, (Array.range (2 ^ (k + 1))).map (· % 2 ^ k)⟩

def num : St → Nat
  | .A => 0
  | .B => 1
  | .C => 2
  | .D => 3

def st (k : Nat) : St := [.A, .B, .C, .D].getD k .A

def cert : Bool := run trans (window 3) (window 3) [.A, .B, .C, .D] num st .A 20

theorem not_halts : ¬ Halts trans (blankCfg .A) :=
  run_not_halts (by intro s; cases s <;> simp) (show cert = true by native_decide)

end Test.DfaPair
