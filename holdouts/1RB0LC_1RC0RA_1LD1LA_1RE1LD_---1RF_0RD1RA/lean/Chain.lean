import TripRules

/-!
# 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA: the counter-chain rule for a trip into the word

A *trip* on a word: the head is in state A on the last cell of the word (a 1), moving left, and comes back in state B
on the first cell right of the word, without looking at anything right of the word.  `Trip P Q`: the word `P 1`
(left tape `P`, nearest cell first, and the cell under the head) becomes the word `Q`.

* `trip_inc'` (from `TripRules.trip_inc`): a word that ends `0 1 0 1^(4n+1)` gets its last zero-bit set and the n
  one-bits after it cleared: the binary increment of the rightmost counter.
* `trip_sep`: **the carry through a separator**.  If the word ends `U 0 1^(4m+5) 0 1^(4n+1)` (the rightmost counter is
  all ones, the separator has 4(m+1)+1 cells), one trip is `2^m` trips on `U` in a row; the separator comes back
  unchanged and the last block becomes `1` and n zero-bits.  During the trip the separator is a clock
  `1010 g_0 .. g_(m-1) 111` (`clk`), a binary counter that counts the trips on `U` (`clk_step`).
* `trip_turn'`: the increment for a last block of any odd length.
* `trip_even'`: a last block of even length (the other way a trip ends at the last block).
* `visit_x_one`: a right-end visit with x = 1 leads in 22 steps to the next visit, with x ≥ 4.
* `walk_into_clock`: the walk of F (rules `hop_start`, `walk_alt`, `walk_glitch`, `walk_stop` of `TripRules.lean`) stops
  at the first two 1s of a clock.
* `trip_two_levels`: an instance that chains the two (two increments of the counter left of a separator of 9 cells).

Together these are the rule of `py/tripmap.py` (`trip_model`) for words of blocks 4m+1: `trip_sep` is its recursion,
`trip_inc'` its base case.  Kernel only.
-/

namespace H133770

open TM

/-- Clock digits: `1111` is 0, `1110` is 1. -/
def G0 : List Bool := [true, true, true, true]
def G1 : List Bool := [true, true, true, false]

/-- `m` clock digits showing `k`, low digit first, in front of `T`. -/
def grp : Nat → Nat → Tape → Tape
  | 0, _, T => T
  | m + 1, k, T => app (if k % 2 = 1 then G1 else G0) (grp m (k / 2) T)

theorem grp_succ (m k : Nat) (T : Tape) :
    grp (m + 1) k T = app (if k % 2 = 1 then G1 else G0) (grp m (k / 2) T) := rfl

theorem grp_zero (m : Nat) (T : Tape) : grp m 0 T = rep m G0 T := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [grp_succ, rep_succ]
    have e : (0 : Nat) / 2 = 0 := rfl
    rw [e, ih]; rfl

theorem grp_full (m : Nat) (T : Tape) : grp m (2 ^ m - 1) T = rep m G1 T := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hp : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
    have pos : 0 < 2 ^ m := Nat.pow_pos (by decide)
    have e1 : (2 ^ (m + 1) - 1) % 2 = 1 := by omega
    have e2 : (2 ^ (m + 1) - 1) / 2 = 2 ^ m - 1 := by omega
    rw [grp_succ, rep_succ, e1, e2, ih]; rfl

/-- Adding one to a counter that is not full: the low ones become zeros and the first zero becomes a one. -/
theorem grp_inc (m : Nat) : ∀ (k : Nat) (T : Tape), k + 1 < 2 ^ m →
    ∃ (j : Nat) (T' : Tape), grp m k T = rep j G1 (app G0 T') ∧ grp m (k + 1) T = rep j G0 (app G1 T') := by
  induction m with
  | zero => intro k T h; simp at h
  | succ m ih =>
    intro k T h
    have hp : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
    by_cases hk : k % 2 = 1
    · have h' : k / 2 + 1 < 2 ^ m := by omega
      obtain ⟨j, T', h1, h2⟩ := ih (k / 2) T h'
      refine ⟨j + 1, T', ?_, ?_⟩
      · rw [grp_succ, ite_eq_left hk, h1]; rfl
      · have e1 : ¬ (k + 1) % 2 = 1 := by omega
        have e2 : (k + 1) / 2 = k / 2 + 1 := by omega
        rw [grp_succ, ite_eq_right e1, e2, h2]; rfl
    · refine ⟨0, grp m (k / 2) T, ?_, ?_⟩
      · rw [grp_succ, ite_eq_right hk]; rfl
      · have e1 : (k + 1) % 2 = 1 := by omega
        have e2 : (k + 1) / 2 = k / 2 := by omega
        rw [grp_succ, ite_eq_left e1, e2]; rfl

/-- The clock made from a separator: `1010`, then `m` digits showing `k`, then `T`. -/
def clk (m k : Nat) (T : Tape) : Tape := cons true (cons false (cons true (cons false (grp m k T))))

/-- A clock that is not full counts one up and sends the head back in A (for any tape after the digits). -/
theorem clk_step (m k : Nat) (L T : Tape) (h : k + 1 < 2 ^ m) :
    ∃ s, steps s (⟨cons true L, clk m k T, .B⟩ : Cfg St) = some ⟨L, cons true (clk m (k + 1) T), .A⟩ := by
  obtain ⟨j, T', h1, h2⟩ := grp_inc m k T h
  refine ⟨14 * j + 27, ?_⟩
  have e : cons true (cons true (rep j [true, true, true, true] (cons true (cons false T')))) = rep j G0 (app G1 T') :=
    rep_rotate j [true, true] G0 G0 rfl (cons true (cons false T'))
  unfold clk
  rw [h1, h2, ← e]
  exact clk_inc j L T'

/-- A trip: from A on the last cell (a 1) of the word `P 1` to B just right of the word `Q`. -/
def Trip (P Q : Tape) : Prop := ∀ R : Tape, ∃ s, steps s (⟨P, cons true R, .A⟩ : Cfg St) = some ⟨Q, R, .B⟩

/-- The increment of the rightmost counter, as a trip. -/
theorem trip_inc' (n : Nat) (L : Tape) :
    Trip (rep n G0 (cons false (cons true (cons false L))))
      (cons true (rep n [false, true, false, true] (cons true (cons true (cons true L))))) :=
  fun R => ⟨_, trip_inc n L R⟩

/-- **The carry through a separator.**  `P i 1` are words with a trip from each to the next, `2^m` of them.  Then on
the word `P 0 1 · 0 · 1^(4m+5) · 0 · 1^(4n+1)` one trip gives `P (2^m) 1 · 0 · 1^(4m+5) · 0 · 1 (01)^(2n)`. -/
theorem trip_sep (m n : Nat) (P : Nat → Tape) (h : ∀ i, i < 2 ^ m → Trip (P i) (cons true (P (i + 1)))) :
    Trip (rep n G0 (cons false (cons true (cons true (cons true (cons true (cons true (rep m G0 (cons false (cons true (P 0)))))))))))
      (cons true (cons false (rep n [true, false, true, false] (cons true (cons true (cons true (cons true
        (rep m G0 (cons true (cons false (cons true (P (2 ^ m))))))))))))) := by
  intro R
  have pos : 0 < 2 ^ m := Nat.pow_pos (by decide)
  let T0 : Tape := cons true (cons true (cons true (cons false (rep n [true, false, true, false] R))))
  have hd := descend m n (P 0) R
  have e0 : cons true (rep m [true, true, true, true] (cons true (cons true (cons false (rep n [true, false, true, false] R)))))
      = grp m 0 T0 := by
    rw [grp_zero]
    exact rep_rotate m [true] G0 G0 rfl (cons true (cons true (cons false (rep n [true, false, true, false] R))))
  have hd' : steps (4 * m + 4 * n + 14) ⟨rep n G0 (cons false (cons true (cons true (cons true (cons true (cons true
        (rep m G0 (cons false (cons true (P 0)))))))))), cons true R, .A⟩ = some ⟨P 0, cons true (clk m 0 T0), .A⟩ := by
    unfold clk; rw [← e0]; exact hd
  have inv : ∀ k, k < 2 ^ m →
      ∃ s, steps s ⟨P 0, cons true (clk m 0 T0), .A⟩ = some ⟨cons true (P (k + 1)), clk m k T0, .B⟩ := by
    intro k
    induction k with
    | zero => intro _; exact h 0 pos (clk m 0 T0)
    | succ k ih =>
      intro hk
      obtain ⟨s1, h1⟩ := ih (by omega)
      obtain ⟨s2, h2⟩ := clk_step m k (P (k + 1)) T0 hk
      obtain ⟨s3, h3⟩ := h (k + 1) hk (clk m (k + 1) T0)
      exact ⟨s1 + s2 + s3, steps_seq trans (steps_seq trans h1 h2) h3⟩
  obtain ⟨s, hs⟩ := inv (2 ^ m - 1) (by omega)
  have e1 : 2 ^ m - 1 + 1 = 2 ^ m := by omega
  rw [e1] at hs
  have ho := clk_over m n (cons true (P (2 ^ m))) R
  have hs' : steps s ⟨P 0, cons true (clk m 0 T0), .A⟩
      = some ⟨cons true (P (2 ^ m)), cons true (cons false (cons true (cons false (rep m [true, true, true, false] T0)))), .B⟩ := by
    have e2 : grp m (2 ^ m - 1) T0 = rep m G1 T0 := grp_full m T0
    unfold clk at hs; rw [e2] at hs; exact hs
  exact ⟨_, steps_seq trans (steps_seq trans hd' hs') ho⟩

/-- An instance: the word ends `0 1 0 1 0 1 0 1 · 0 · 1^9 · 0 · 1^(4n+1)`.  The separator of 9 cells passes two
increments to the counter on its left (`00` becomes `10`). -/
theorem trip_two_levels (n : Nat) (L : Tape) :
    Trip (rep n G0 (cons false (cons true (cons true (cons true (cons true (cons true (rep 1 G0 (cons false (cons true
        (cons false (cons true (cons false (cons true (cons false (cons true (cons false L)))))))))))))))))
      (cons true (cons false (rep n [true, false, true, false] (cons true (cons true (cons true (cons true
        (rep 1 G0 (cons true (cons false (cons true
          (cons false (cons true (cons false (cons true (cons true (cons true (cons true L)))))))))))))))))) := by
  let P : Nat → Tape := fun i => match i with
    | 0 => cons false (cons true (cons false (cons true (cons false (cons true (cons false L))))))
    | 1 => cons true (cons true (cons true (cons true (cons false (cons true (cons false L))))))
    | _ => cons false (cons true (cons false (cons true (cons true (cons true (cons true L))))))
  have h : ∀ i, i < 2 ^ 1 → Trip (P i) (cons true (P (i + 1))) := by
    intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact trip_inc' 0 (cons true (cons false (cons true (cons false L))))
    · exact trip_inc' 1 L
  exact trip_sep 1 n P h

/-- The increment for a last block of any odd length after `0 1 0`. -/
theorem trip_turn' (j : Nat) (L : Tape) :
    Trip (rep j [true, true] (cons false (cons true (cons false L))))
      (cons true (rep j [false, true] (cons true (cons true (cons true L))))) :=
  fun R => ⟨_, trip_turn j L R⟩

/-- A last block of even length: the 0 before it is filled and the block becomes single 1s.  Together with
`trip_inc'` (odd length after `0 1 0`) these are the trips that end at the last block. -/
theorem trip_even' (n : Nat) (L : Tape) :
    Trip (rep n [true, true] (cons true (cons false L)))
      (cons true (rep n [false, true] (cons false (cons true L)))) :=
  fun R => ⟨_, trip_even n L R⟩

/-- **The class V at x = 1.**  A right-end visit: the head in C on a cell with two blank cells from it on, the tape
before it ending `0 1 0 1 0 1 1`.  After 22 steps the head is in C two cells further right, and the tape before it
ends `1 1 1 1 0 1 0 1 1`: whatever block stood left of the `0` has grown by four 1s, so the next visit has x ≥ 4
(README, "A class of tapes that looks closed"). -/
theorem visit_x_one (L R : Tape) :
    steps 22 ⟨cons true (cons true (cons false (cons true (cons false (cons true (cons false L)))))),
        cons false (cons false R), .C⟩
      = some ⟨cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true L)))))))),
        R, .C⟩ :=
  visit_one L R

/-- **A walk of F into a clock stops.**  F on a cleared cell, then any number of `0 1`, then the start of a clock or
of any block of at least four cells that the head has just crossed (`1 0 1 0 1 1`): F ends on the second of the two
1s and the head goes on in A.  With a block of two or three cells there are no two 1s (`1 0 1 0 0` or `1 0 1 0 1 0`)
and the walk goes on to the right; this is the bound x ≥ 4 of the class V. -/
theorem walk_into_clock (n : Nat) (L R : Tape) :
    ∃ s, steps s ⟨L, rep n [false, true] (cons false (cons true (cons false (cons true (cons false (cons true
        (cons true R))))))), .F⟩
      = some ⟨cons true (cons true (cons true (cons true (cons true (cons true (cons true (rep n [true, true] L))))))),
        R, .A⟩ := by
  have h1 := walk_alt n L (cons false (cons true (cons false (cons true (cons false (cons true (cons true R)))))))
  have h2 : steps 13 ⟨rep n [true, true] L, cons false (cons true (cons false (cons true (cons false (cons true
      (cons true R)))))), .F⟩
      = some ⟨cons true (cons true (cons true (cons true (cons true (cons true (cons true (rep n [true, true] L))))))),
        R, .A⟩ := rfl
  exact ⟨_, steps_seq trans h1 h2⟩

end H133770
