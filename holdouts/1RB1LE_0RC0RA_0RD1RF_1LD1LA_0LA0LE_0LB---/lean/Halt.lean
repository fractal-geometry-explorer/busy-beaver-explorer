import Rows

/-!
# From blank tape to the halt of 1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---, round by round

Written by hand.  `halts_of_rounds`: if the rounds computed by `feedX` from the blank word reach `Res.halt`, the machine halts from blank
tape.  `c/omegafast.cpp` runs these rounds (rows of counters by `RowLaw.law`) and reaches the halt in round 2,774; that run
in Lean, with a faster proved program, is `End.lean`.  `late_halts` is the end of it on a short tape, evaluated by compiled code.
-/

namespace H103399

open TM

/-- `n` rounds from the word `w`, each with `pad` blank cells read after it: does one of them halt? -/
def rounds (f pad : Nat) : Nat → List Bool → Bool
  | 0, _ => false
  | n + 1, w =>
    match feedX f x0 (w ++ zs pad) with
    | .ok o [] => rounds f pad n (false :: o)
    | .halt => true
    | _ => false

theorem app_zs_blank' (k : Nat) : app (zs k) blank = blank := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [zs, List.replicate_succ, app_cons] at *
    rw [ih]; funext n; cases n <;> rfl

theorem rounds_halt {f pad : Nat} (n : Nat) : ∀ w : List Bool, rounds f pad n w = true → Halts trans (Start (app w blank)) := by
  induction n with
  | zero => intro w h; cases h
  | succ n ih =>
    intro w h
    have e : app w blank = app (w ++ zs pad) blank := by rw [← app_app, app_zs_blank']
    unfold rounds at h
    rw [e]
    split at h
    · rename_i o hr; exact (round_ok hr blank).halts (ih _ h)
    · rename_i hr; exact round_halts hr blank
    · cases h

/-- **The way to a proof of the halt.** -/
theorem halts_of_rounds {f pad n : Nat} (h : rounds f pad n [] = true) : HaltsFromBlank :=
  Rch.halts (d := Start blank) ⟨1, rfl⟩ (rounds_halt n [] h)

/-- The first 400 cells of the word after round 2,752 of the run in C++ (`c/word2752.txt`). -/
def late : List Bool := ("0000000000000000000000000101010110000000010101011000000000000000000101010111010101110101011101010110" ++
  "0000000101011100000000101010110000101010111010101100000101010111010101100000000000001010111000010101" ++
  "0111010101100011111010101011000000001010101110101011000000000000000000011111000000000101010111010101" ++
  "1101010110000101010110000000010101011101010111010101100001010101100001010101110101011101010111010101").toList.map (· == '1')

/-- From these cells, with blank tape behind them, the machine halts within 22 rounds. -/
theorem late_halts : Halts trans (Start (app late blank)) :=
  rounds_halt (f := 100000) (pad := 400) 22 late (by native_decide)

end H103399
