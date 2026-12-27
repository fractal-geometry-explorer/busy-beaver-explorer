import Machine

/-!
# 1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD halts exactly when A meets `110001`

The machine stops when C reads 0.  C is entered from B on a 0, and B runs left over 1s from a place that A chose, so
the halt is decided by what stands to the left of A.  `Inv` lists, state by state, what the last few moves have
written next to the head.  It is kept by every step except one: A on the first cell of `1 1 0 0 0 1`, which halts
10 steps later whatever the rest of the tape is.

* `turn_context`: until then, the tape to the left of A at a turn (A on 0, next cell 1) ends in `101` or `1011`.
* `halts_iff`: the machine halts from blank tape if and only if at some step the head is in state A on the first cell
  of a word `1 1 0 0 0 1`.
-/

namespace H180739

open TM

/-- A on the first cell of `1 1 0 0 0 1`. -/
def Meets (c : Config) : Prop :=
  c.st = .A ∧ c.r 0 = true ∧ c.r 1 = true ∧ c.r 2 = false ∧ c.r 3 = false ∧ c.r 4 = false ∧ c.r 5 = true

/-- What the last moves leave next to the head, as long as no `Meets` has happened. -/
def Inv (c : Config) : Prop :=
  match c.st with
  | .A => c.l 0 = true ∧ ((c.l 1 = false ∧ c.l 2 = true) ∨ (c.l 1 = true ∧ c.l 2 = false ∧ c.l 3 = true) ∨
      ¬ (c.r 0 = false ∧ c.r 1 = true))
  | .B => (c.r 0 = false ∧ c.l 0 = true) ∨
      (c.r 0 = true ∧ ∃ k, (∀ i, i < k → c.l i = true) ∧ c.l k = false ∧ c.l (k + 1) = true)
  | .C => c.r 0 = true ∧ c.r 1 = true
  | .D => (c.l 0 = false ∧ c.l 1 = true ∧
        ¬ (c.r 0 = true ∧ c.r 1 = false ∧ c.r 2 = false ∧ c.r 3 = false ∧ c.r 4 = true)) ∨
      (c.l 0 = true ∧ c.l 1 = false ∧ c.l 2 = true) ∨
      (c.l 0 = true ∧ c.l 1 = false ∧ ¬ (c.r 0 = false ∧ c.r 1 = false ∧ c.r 2 = true)) ∨
      c.r 1 = true ∨ (c.r 1 = false ∧ c.r 2 = false ∧ c.r 3 = true) ∨ (c.l 0 = true ∧ c.r 0 = true)
  | .E => (c.l 0 = false ∧ c.l 1 = true) ∨
      (c.l 0 = false ∧ ¬ (c.r 0 = false ∧ c.r 1 = false ∧ c.r 2 = false ∧ c.r 3 = true)) ∨ c.r 1 = true
  | .F => c.r 1 = false ∧ (c.r 0 = false ∨ c.r 2 = true)

theorem cons_one (a : Bool) (s : Tape) : cons a s 1 = s 0 := rfl
theorem cons_two (a : Bool) (s : Tape) : cons a s 2 = s 1 := rfl
theorem cons_three (a : Bool) (s : Tape) : cons a s 3 = s 2 := rfl
theorem tail_apply (s : Tape) (n : Nat) : tail s n = s (n + 1) := rfl

set_option linter.unusedSimpArgs false in
/-- Every step from a tape with `Inv` that is not a meeting goes through and keeps `Inv`. -/
theorem inv_step (c : Config) (h : Inv c) (hm : ¬ Meets c) : ∃ c', step c = some c' ∧ Inv c' := by
  obtain ⟨l, r, q⟩ := c
  cases q <;> cases h0 : r 0 <;>
    simp only [Inv, Meets, step, TM.step, trans, h0, cons_zero, cons_one, cons_two, cons_three, tail_apply] at h hm ⊢
  -- A reads 0
  · refine ⟨_, rfl, ?_⟩
    simp only [Inv, cons_zero, tail_apply]
    cases h1 : r 1
    · exact .inl ⟨rfl, trivial⟩
    · refine .inr ⟨rfl, ?_⟩
      obtain ⟨a, ⟨b, d⟩ | ⟨b, d, e⟩ | b⟩ := h
      · exact ⟨2, fun i hi => by match i, hi with | 0, _ => rfl | 1, _ => exact a, b, d⟩
      · exact ⟨3, fun i hi => by match i, hi with | 0, _ => rfl | 1, _ => exact a | 2, _ => exact b, d, e⟩
      · simp [h1] at b
  -- A reads 1
  · refine ⟨_, rfl, ?_⟩
    simp only [Inv, cons_zero, cons_one, tail_apply]
    refine .inl ⟨trivial, h.1, fun e => hm ⟨trivial, trivial, e⟩⟩
  -- B reads 0
  · refine ⟨_, rfl, ?_⟩
    simp_all [Inv, cons_one]
  -- B reads 1
  · refine ⟨_, rfl, ?_⟩
    simp only [Inv, cons_zero, tail_apply]
    simp at h
    obtain ⟨k, a, b, d⟩ := h
    cases k with
    | zero => exact .inl ⟨b, d⟩
    | succ k => exact .inr ⟨a 0 (by omega), k, fun i hi => a (i + 1) (by omega), b, d⟩
  -- C reads 0: excluded
  · simp at h
  all_goals
    refine ⟨_, rfl, ?_⟩
    simp only [Inv, cons_zero, cons_one, cons_two, cons_three, tail_apply]
    simp_all
  all_goals
    cases h1 : r 1 <;> cases h2 : r 2 <;> cases h3 : r 3 <;> cases h4 : r 4 <;> cases h5 : l 0 <;> cases h6 : l 1 <;>
      cases h7 : l 2 <;> simp_all

/-- A meeting halts: C reads 0 ten steps later, whatever stands on the rest of the tape. -/
theorem meets_halts (c : Config) (h : Meets c) : ∃ c', steps 10 c = some c' ∧ step c' = none := by
  obtain ⟨l, r, q⟩ := c
  obtain ⟨hq, h0, h1, h2, h3, h4, h5⟩ := h
  simp only at hq h0 h1 h2 h3 h4 h5
  subst hq
  have hr : r = app [true, true, false, false, false, true] (fun n => r (n + 6)) := by
    funext n
    match n with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h4
    | 5 => exact h5
    | n + 6 => rfl
  rw [hr]
  exact ⟨_, rfl, rfl⟩

/-- Without a meeting the run goes on for ever, and `Inv` holds from step 1. -/
theorem runs_on (h : ∀ n c, steps n init = some c → ¬ Meets c) :
    ∀ n, ∃ c, steps (n + 1) init = some c ∧ Inv c := by
  intro n
  induction n with
  | zero => exact ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩
  | succ n ih =>
    obtain ⟨c, hc, hi⟩ := ih
    obtain ⟨c', hs, hi'⟩ := inv_step c hi (h _ c hc)
    refine ⟨c', steps_seq trans hc (b := 1) ?_, hi'⟩
    have := steps_succ_of_step trans 0 hs
    simpa using this

/-- **What stands to the left of a turn.**  As long as nothing has met `110001`, whenever A reads 0 with a 1 after it the
tape to the left of A ends in `1 0 1` or in `1 0 1 1` (`c.l 0` is the cell next to A). -/
theorem turn_context (h : ∀ n c, steps n init = some c → ¬ Meets c) (n : Nat) (c : Config)
    (hc : steps (n + 1) init = some c) (hA : c.st = .A) (h0 : c.r 0 = false) (h1 : c.r 1 = true) :
    (c.l 0 = true ∧ c.l 1 = false ∧ c.l 2 = true) ∨
      (c.l 0 = true ∧ c.l 1 = true ∧ c.l 2 = false ∧ c.l 3 = true) := by
  obtain ⟨c', hc', hi⟩ := runs_on h n
  rw [hc] at hc'
  cases hc'
  simp only [Inv, hA] at hi
  obtain ⟨a, b | b | b⟩ := hi
  · exact .inl ⟨a, b⟩
  · exact .inr ⟨a, b⟩
  · exact absurd ⟨h0, h1⟩ b

/-- **The machine halts from blank tape exactly when A at some step stands on the first cell of `1 1 0 0 0 1`.** -/
theorem halts_iff : HaltsFromBlank ↔ ∃ n c, steps n init = some c ∧ Meets c := by
  constructor
  · intro hh
    apply Classical.byContradiction
    intro hn
    refine not_halts_of_forall trans (c := init) (fun n => ?_) hh
    cases n with
    | zero => exact ⟨_, rfl⟩
    | succ n =>
      obtain ⟨c, hc, _⟩ := runs_on (fun n c hc hm => hn ⟨n, c, hc, hm⟩) n
      exact ⟨c, hc⟩
  · rintro ⟨n, c, hc, hm⟩
    obtain ⟨c', hs, hz⟩ := meets_halts c hm
    exact ⟨n + 10, c', steps_seq trans hc hs, hz⟩

end H180739

#print axioms H180739.halts_iff
#print axioms H180739.turn_context
