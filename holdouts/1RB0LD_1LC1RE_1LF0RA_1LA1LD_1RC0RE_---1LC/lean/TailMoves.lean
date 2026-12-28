import Machine

/-!
# Three moves on the right half of the tape

Written by hand.  From step 12 on, the run can be cut at the moments when the head stands in state D on a cell that it has not seen since the last such
moment, with a word `x` to its right and blank tape behind `x`.  What happens next depends only on the next one or two cells to the left:

* a 1: the word becomes `1 x`;
* `0 1` (the 0 further left): the word becomes `0 1 x`;
* `0 0`: the head turns, runs into `x` from `1 1`, and comes back.  The word becomes `bounce x`, whatever is further left.

The first word is `0 1`.  `not_halts_of_tails`: if `bounce` gives a word for every word that these three moves make from `0 1`, the machine never halts.
-/

namespace H125234

open TM

/-- The head runs on `l` (nearest cell first) and `r` until it leaves `l` to the left in state D; the result is the word on its right then.
`none`: the steps run out, the machine halts, or the head leaves in another state. -/
def runs : Nat → List Bool → List Bool → St → Option (List Bool)
  | 0, _, _, _ => none
  | n + 1, l, r, q =>
    match trans q (r.headD false) with
    | none => none
    | some (b, .R, q') => runs n (b :: l) r.tail q'
    | some (b, .L, q') =>
      match l with
      | a :: l => runs n l (a :: b :: r.tail) q'
      | [] => if q' = .D then some (b :: r.tail) else none

/-- The third move, with at most `n` steps. -/
def bounce (n : Nat) (x : List Bool) : Option (List Bool) := runs n [true, true] x .E

/-- D on the first cell left of the word `x`, blank tape behind `x`. -/
def At (L : Tape) (x : List Bool) : Config := ⟨tail L, cons (L 0) (app x blank), .D⟩

theorem app_read (r : List Bool) : app r blank = cons (r.headD false) (app r.tail blank) := by
  cases r with
  | nil => exact cons_false_blank.symm
  | cons a r => rfl

theorem runs_sound (L : Tape) : ∀ (n : Nat) (l r : List Bool) (q : St) (y : List Bool), runs n l r q = some y →
    ∃ t, 1 ≤ t ∧ steps t ⟨app l L, app r blank, q⟩ = some (At L y)
  | 0, _, _, _, _, h => by cases h
  | n + 1, l, r, q, y, h => by
    unfold runs at h
    rw [app_read r]
    split at h
    · cases h
    · rename_i b q' e
      obtain ⟨t, _, ht⟩ := runs_sound L n _ _ _ _ h
      refine ⟨t + 1, by omega, (steps_succ_of_step trans t ?_).trans ht⟩
      show TM.step trans _ = _
      simp only [TM.step, cons, e]
      rfl
    · rename_i b q' e
      split at h
      · rename_i a l
        obtain ⟨t, _, ht⟩ := runs_sound L n _ _ _ _ h
        refine ⟨t + 1, by omega, (steps_succ_of_step trans t ?_).trans ht⟩
        show TM.step trans _ = _
        simp only [TM.step, cons, e]
        rfl
      · split at h
        · rename_i hq
          cases h
          subst hq
          refine ⟨1, by omega, ?_⟩
          show TM.steps trans 1 _ = _
          simp only [TM.steps, TM.step, cons, e]
          rfl
        · cases h

/-- The words that the three moves make from `0 1`. -/
inductive Tails : List Bool → Prop where
  | start : Tails [false, true]
  | one {x} : Tails x → Tails (true :: x)
  | pair {x} : Tails x → Tails (false :: true :: x)
  | turn {n x y} : Tails x → bounce n x = some y → Tails y

theorem split_tape (L : Tape) : L = cons (L 0) (tail L) := by
  funext i; exact match i with | 0 => rfl | _ + 1 => rfl

/-- From one such moment to the next. -/
theorem next_word (H : ∀ x, Tails x → ∃ n y, bounce n x = some y) {x : List Bool} (hx : Tails x) (L : Tape) :
    ∃ t y L', 1 ≤ t ∧ Tails y ∧ steps t (At L x) = some (At L' y) := by
  cases h0 : L 0 with
  | true => exact ⟨1, _, tail L, by omega, .one hx, by unfold At; rw [h0]; rfl⟩
  | false =>
    cases h1 : tail L 0 with
    | true =>
      refine ⟨2, _, tail (tail L), by omega, .pair hx, ?_⟩
      unfold At; rw [h0, split_tape (tail L), h1]; rfl
    | false =>
      obtain ⟨n, y, h⟩ := H x hx
      obtain ⟨t, _, ht⟩ := runs_sound (tail (tail L)) n _ _ _ _ h
      refine ⟨3 + t, y, tail (tail L), by omega, .turn hx h, steps_seq trans ?_ ht⟩
      unfold At; rw [h0, split_tape (tail L), h1]; rfl

/-- **If the third move works on every word that the three moves make from `0 1`, the machine never halts from blank tape.** -/
theorem not_halts_of_tails (H : ∀ x, Tails x → ∃ n y, bounce n x = some y) : ¬ HaltsFromBlank := by
  have h : ∀ n, ∃ m L x, n ≤ m ∧ Tails x ∧ steps m init = some (At L x) := by
    intro n
    induction n with
    | zero =>
      refine ⟨12, cons false (cons true blank), [false, true], by omega, .start, ?_⟩
      show TM.steps trans 12 (FCfg.blank St.A).toCfg = _
      rw [FCfg.steps_eq, show TM.fsteps trans 12 (FCfg.blank .A) = some (⟨[true], [false, false, true], .D⟩ : FCfg St) by decide +kernel]
      rfl
    | succ n ih =>
      obtain ⟨m, L, x, hm, hx, hs⟩ := ih
      obtain ⟨t, y, L', ht, hy, hs'⟩ := next_word H hx L
      exact ⟨m + t, L', y, by omega, hy, steps_seq trans hs hs'⟩
  refine not_halts_of_forall trans fun n => ?_
  obtain ⟨m, L, x, hm, _, hs⟩ := h n
  rw [show m = n + (m - n) by omega] at hs
  exact steps_le trans hs

end H125234
