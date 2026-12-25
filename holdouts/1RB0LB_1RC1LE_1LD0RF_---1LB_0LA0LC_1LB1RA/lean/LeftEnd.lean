import Machine

/-! # 1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA: the first 64 cells at the left end do not exclude a halt

By `halt_untouched` a halt can only happen at the left end of the visited tape.  In the run from blank tape the first 64
cells there alternate between two words, `W₁` and `W₂`, which suggests a proof of the form "whatever stands further right,
these cells never let the machine halt".  That statement is false for both words:

* `real_visit₁`, `real_visit₂`: after 6,732 and 135,958 steps from blank tape the head is in state B on the leftmost visited
  cell, and the tape starts with `W₁` and `W₂`;
* `halts_beyond_W₁`, `halts_beyond_W₂`: from the same 64 cells followed by `X₁` or `X₂` (blank elsewhere), with the same head
  position and state, the machine halts after 7,784 and 6,706 steps.

So a proof has to use something about the tape beyond these cells.  This says nothing about the run from blank tape itself.
The words `X₁`, `X₂` were found by `c/leftend_search.cpp`; here the kernel checks them on the list simulator of `TM.Fin`. -/

namespace H154458

open TM

/-- A word over `0`, `1` as a list of cells. -/
def word (s : String) : List Bool := s.toList.map (· == '1')

/-- The two words that the first 64 cells at the left end alternate between. -/
def W₁ : List Bool := word "0110101010010011101001001001001010100100100100100100111010010010"
def W₂ : List Bool := word "0110101010010010010010101110100100100100100100111010010010010101"

/-- Continuations that make the machine halt. -/
def X₁ : List Bool := word "00110111100011111010011011110010011001001111011110000000010000010010011000"
def X₂ : List Bool := word "00101000100000100010010000111000100000"

theorem W₁_length : W₁.length = 64 := by decide +kernel
theorem W₂_length : W₂.length = 64 := by decide +kernel

/-- The run from blank tape reaches the left end with `W` there, from a check on lists. -/
theorem visit_of_check {n : Nat} {W : List Bool} {q : St}
    (h : (fsteps n (FCfg.blank .A)).map (fun c => (c.l, c.r.take W.length, c.st)) = some ([], W, q)) :
    ∃ R : Tape, steps n init = some ⟨blank, app W R, q⟩ := by
  cases hc : fsteps n (FCfg.blank .A) with
  | none => rw [hc] at h; exact absurd h (by simp)
  | some c =>
    obtain ⟨l, r, s⟩ := c
    rw [hc] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, hr, rfl⟩ := h
    refine ⟨app (r.drop W.length) blank, ?_⟩
    have := FCfg.steps_eq trans n (FCfg.blank St.A)
    rw [show TM.fsteps trans n (FCfg.blank St.A) = _ from hc] at this
    have hw := List.take_append_drop W.length r
    rw [hr] at hw
    rw [app_app, hw]
    exact this

/-- A halt from a tape given by lists, from a check on lists. -/
theorem halts_of_check {n : Nat} {W X : List Bool} {q : St}
    (h : ((fsteps n ⟨[], W ++ X, q⟩).map fun c => (fstep c).isNone) = some true) :
    TM.Halts trans ⟨blank, app W (app X blank), q⟩ := by
  cases hc : fsteps n ⟨[], W ++ X, q⟩ with
  | none => rw [hc] at h; exact absurd h (by simp)
  | some c =>
    rw [hc] at h
    have h1 := FCfg.steps_eq trans n ⟨[], W ++ X, q⟩
    rw [show TM.fsteps trans n ⟨[], W ++ X, q⟩ = _ from hc] at h1
    refine ⟨n, c.toCfg, ?_, ?_⟩
    · rw [app_app]; exact h1
    · rw [FCfg.step_eq]
      have : fstep c = none := by simpa using h
      rw [show TM.fstep trans c = none from this]; rfl

theorem real_visit₁ : ∃ R : Tape, steps 6732 init = some ⟨blank, app W₁ R, .B⟩ :=
  visit_of_check (by decide +kernel)

theorem real_visit₂ : ∃ R : Tape, steps 135958 init = some ⟨blank, app W₂ R, .B⟩ :=
  visit_of_check (by decide +kernel)

/-- The same left ends, followed by `X₁` and `X₂`, halt. -/
theorem halts_beyond_W₁ : TM.Halts trans ⟨blank, app W₁ (app X₁ blank), .B⟩ :=
  halts_of_check (n := 7784) (by decide +kernel)

theorem halts_beyond_W₂ : TM.Halts trans ⟨blank, app W₂ (app X₂ blank), .B⟩ :=
  halts_of_check (n := 6706) (by decide +kernel)

/-- No proof can rest on these 64 cells alone: it is false that every tape beyond them keeps the machine running. -/
theorem left_end_not_enough :
    (¬ ∀ R : Tape, ¬ TM.Halts trans ⟨blank, app W₁ R, .B⟩) ∧ ¬ ∀ R : Tape, ¬ TM.Halts trans ⟨blank, app W₂ R, .B⟩ :=
  ⟨fun h => h _ halts_beyond_W₁, fun h => h _ halts_beyond_W₂⟩

end H154458
