import TwinE

/-!
# After a break on `D> 1 0`: this machine is tied to the partner again

`TwinE.lean` follows 1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA ("M") against
1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF ("P") up to the first break.  P's run from blank tape ends at a break on
`D> 1` (P halts there: `H58953.halts` in P's folder, after 6,630,055,723 steps), with a 0 in the cell after the 1.
This file says what M does from such a break, with no assumption:

* `after_break_one`: on `D> 1 0` M makes two steps (`D` writes 0 and steps right, `E` writes 1 and steps left) and
  then stands in F on the break tape with the two cells changed to `0 1`.  P's state E on that same tape is paired
  with it (`Sim.same`).
* `sim_or_break_from`: from any pair in `Sim`, `n` steps of P are matched by `m` steps of M, `n ≤ m ≤ 3n`, with the
  two configurations in `Sim` again, up to the next break of that run of P.
* `not_halts_of_noBreakFrom`: if that run of P never reaches a break, M does not halt from there.

So M's question after the break is P's question from a new start: P in state E on the break tape with `1 0`
replaced by `0 1`.  On `D> 1 1` instead M would halt at its second step (`E` reads 1).
-/

namespace H139893

open TM

/-- Two steps of this machine from a break on `D> 1 0`, and the partner configuration it is then tied to. -/
theorem after_break_one (l r : Tape) (hx : r 0 = true) (hy : r 1 = false) :
    steps 2 ⟨l, r, .D⟩ = some ⟨l, cons false (cons true (tail (tail r))), .F⟩ ∧
    Sim ⟨l, cons false (cons true (tail (tail r))), .F⟩ ⟨l, cons false (cons true (tail (tail r))), .E⟩ := by
  have e : tail r 0 = false := hy
  refine ⟨?_, Sim.same _ _ _ _ rfl⟩
  simp [steps, TM.steps, TM.step, trans, hx, e]

/-- On `D> 1 1` this machine halts at its second step. -/
theorem after_break_one_one (l r : Tape) (hx : r 0 = true) (hy : r 1 = true) :
    ∃ c', step ⟨l, r, .D⟩ = some c' ∧ step c' = none := by
  have e : tail r 0 = true := hy
  simp [step, TM.step, trans, hx, e]

/-- The two runs from a pair of configurations: `n` steps of the partner, `m` of this machine, `n ≤ m ≤ 3n`. -/
def RunFrom (c₀ : Config) (d₀ : Twin.Config) (n : Nat) (c : Config) (d : Twin.Config) : Prop :=
  Twin.steps n d₀ = some d ∧ ∃ m, n ≤ m ∧ m ≤ 3 * n ∧ steps m c₀ = some c

/-- **A slowed-down copy from any tied pair until the next break.** -/
theorem sim_or_break_from {c₀ : Config} {d₀ : Twin.Config} (h₀ : Sim c₀ d₀) (n : Nat) :
    (∃ c d, RunFrom c₀ d₀ n c d ∧ Sim c d) ∨
    (∃ k, k < n ∧ ∃ c d, RunFrom c₀ d₀ k c d ∧ Sim c d ∧ Break d) := by
  induction n with
  | zero => exact .inl ⟨_, _, ⟨rfl, 0, Nat.le_refl _, Nat.le_refl _, rfl⟩, h₀⟩
  | succ n ih =>
    rcases ih with ⟨c, d, ⟨hd, m, h₁, h₂, hc⟩, hs⟩ | ⟨k, hk, h⟩
    · by_cases hb : Break d
      · exact .inr ⟨n, Nat.lt_succ_self n, c, d, ⟨hd, m, h₁, h₂, hc⟩, hs, hb⟩
      · obtain ⟨d', hd', c', hc', hs'⟩ := sim_step hs hb
        refine .inl ⟨c', d', ⟨?_, ?_⟩, hs'⟩
        · exact steps_seq Twin.trans hd (by simp [TM.steps, hd'] : TM.steps Twin.trans 1 d = some d')
        · rcases hc' with hc' | hc'
          · exact ⟨m + 1, by omega, by omega, steps_seq trans hc hc'⟩
          · exact ⟨m + 3, by omega, by omega, steps_seq trans hc hc'⟩
    · exact .inr ⟨k, Nat.lt_succ_of_lt hk, h⟩

/-- No break at any step of the partner's run from `d₀`. -/
def NoBreakFrom (d₀ : Twin.Config) : Prop := ∀ n d, Twin.steps n d₀ = some d → ¬ Break d

/-- If the partner's run from a tied pair never reaches a break, this machine does not halt from there. -/
theorem not_halts_of_noBreakFrom {c₀ : Config} {d₀ : Twin.Config} (h₀ : Sim c₀ d₀) (h : NoBreakFrom d₀) :
    ¬ Halts trans c₀ :=
  not_halts_of_forall trans fun n => by
    rcases sim_or_break_from h₀ n with ⟨c, _, ⟨_, m, h₁, _, hc⟩, _⟩ | ⟨k, _, _, d, ⟨hd, _⟩, _, hb⟩
    · have e : m = n + (m - n) := by omega
      rw [e] at hc
      exact steps_le trans hc
    · exact absurd hb (h k d hd)

/-- A run split at an earlier point. -/
theorem steps_split {a b : Nat} {c c' c'' : Config} (h₁ : steps a c = some c') (h : steps (a + b) c = some c'') :
    steps b c' = some c'' := by
  induction a generalizing c with
  | zero =>
    simp [steps, TM.steps] at h₁
    subst h₁
    simpa using h
  | succ a ih =>
    have e : a + 1 + b = (a + b) + 1 := by omega
    rw [e] at h
    cases hs : TM.step trans c with
    | none => simp [steps, TM.steps, hs] at h₁
    | some d =>
      have h₁' : TM.steps trans (a + 1) c = some c' := h₁
      have h' : TM.steps trans (a + b + 1) c = some c'' := h
      rw [steps_succ_of_step trans a hs] at h₁'
      rw [steps_succ_of_step trans (a + b) hs] at h'
      exact ih h₁' h'

/-- After a break on `D> 1 0`: if the partner, started in E on the changed tape, never reaches a break again,
this machine does not halt from the break. -/
theorem not_halts_after_break (l r : Tape) (hx : r 0 = true) (hy : r 1 = false)
    (h : NoBreakFrom ⟨l, cons false (cons true (tail (tail r))), .E⟩) : ¬ Halts trans ⟨l, r, .D⟩ := by
  obtain ⟨h2, hs⟩ := after_break_one l r hx hy
  intro ⟨n, c', hn, hh⟩
  apply not_halts_of_noBreakFrom hs h
  have hle : 2 ≤ n := by
    apply Classical.byContradiction
    intro hlt
    have h3 := steps_halt trans hn hh (1 - n)
    have e : n + (1 - n + 1) = 2 := by omega
    rw [e] at h3
    have h2' : TM.steps trans 2 ⟨l, r, .D⟩ = some ⟨l, cons false (cons true (tail (tail r))), .F⟩ := h2
    rw [h3] at h2'
    cases h2'
  have e : n = 2 + (n - 2) := by omega
  rw [e] at hn
  exact ⟨n - 2, c', steps_split h2 hn, hh⟩

end H139893
