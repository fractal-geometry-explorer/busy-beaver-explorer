import Seg49669_1
import Seg49669_2
import Seg49669_3
import Seg49669_4
import Seg49669_5
import Seg49669_6
import Seg49669_7
import Seg49669_8

/-! # The charge of round 49,669 never fires

`reach_S0`: the checker follows the 213 groups right of the charged block, on their own orbit, until they are a free
tail, in at most `B0` arrivals (Lean's kernel evaluates it in eight segments `seg1`–`seg8` of 100 moves each: 786 moves of rounds, jumps and
single bounces in all).
`B0 < X0`: the charged block holds more than that.  With `old_charge_harmless`, the pair made in the A phase of
round 49,668 never causes a halt, for all time. -/

namespace H40361

/-- The last checkpoint is a free tail. -/
theorem free_CS8 : freeS CS8 = true := by decide +kernel

/-- The orbit of `S0`, checked by the kernel segment by segment. -/
theorem reach_S0 : reach B0 S0 := by
  have h8 : reach CB8 CS8 := .free free_CS8
  have h7 := moves_sound _ _ _ _ _ seg8 h8
  have h6 := moves_sound _ _ _ _ _ seg7 h7
  have h5 := moves_sound _ _ _ _ _ seg6 h6
  have h4 := moves_sound _ _ _ _ _ seg5 h5
  have h3 := moves_sound _ _ _ _ _ seg4 h4
  have h2 := moves_sound _ _ _ _ _ seg3 h3
  have h1 := moves_sound _ _ _ _ _ seg2 h2
  exact moves_sound _ _ _ _ _ seg1 h1

theorem B0_lt_X0 : B0 < X0 := by decide +kernel

/-- **The old charge is harmless.**  Take any list that has the 213 groups `S0` at its end and, in front of them,
a block of at least `X0` (the charged block of round 49,669 is exactly that, with nothing in front of it).  If the
model halts from there, then at some bounce before the halt the list was `L' ++ (d', x') :: S'` with the block
still nonempty (`x' > B' ≥ 0`), and that bounce halts on `L' ++ [(d', x')]` alone, or `S'` is a free tail (the
pair is gone), or the block is merged into the front block (the pair is gone).  So the pair of the charged block
and its right neighbour never causes a halt. -/
theorem old_charge_49669 (k n0 : Nat) (L : List (Nat × Nat)) (d x : Nat) (hx : X0 ≤ x)
    (h : runM k (.next n0 (L ++ (d, x) :: S0)) = .halt) :
    ∃ j < k, ∃ n0' L' d' x' S' B', runM j (.next n0 (L ++ (d, x) :: S0)) = .next n0' (L' ++ (d', x') :: S') ∧
      reach B' S' ∧ B' < x' ∧
      (bounceM n0' (L' ++ [(d', x')]) = .halt ∨ freeS S' = true ∨ intoFront n0' (L' ++ [(d', x')])) :=
  old_charge_harmless k n0 L d x S0 B0 reach_S0 (by have := B0_lt_X0; omega) h

/-- The same for the state of round 49,669 itself, `(N0; (DX0, X0) :: S0)` (reached from blank tape according to
`py/skip.py`, which is trusted). -/
theorem round49669_harmless (k : Nat) (h : runM k (.next N0 ((DX0, X0) :: S0)) = .halt) :
    ∃ j < k, ∃ n0' L' d' x' S' B', runM j (.next N0 ((DX0, X0) :: S0)) = .next n0' (L' ++ (d', x') :: S') ∧
      reach B' S' ∧ B' < x' ∧
      (bounceM n0' (L' ++ [(d', x')]) = .halt ∨ freeS S' = true ∨ intoFront n0' (L' ++ [(d', x')])) :=
  old_charge_49669 k N0 [] DX0 X0 (Nat.le_refl _) h

end H40361
