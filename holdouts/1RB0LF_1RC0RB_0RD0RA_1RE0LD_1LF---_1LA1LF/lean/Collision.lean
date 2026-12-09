import Machine
import Blank

/-!
# 1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF: the halting collision

The machine halts exactly when its run reaches one local configuration, the *halting collision*: the head in state
B, moving right, steps onto the left end of a block `000` that has a 1 to its right (B, C and D each read a 0 and
move right; E then reads the 1). This is how the head turns at the blank right end (where the cell after `000` is
blank), so a halt needs a block `000` inside the tape that the rightward head meets in phase B.
The halting transition can only be reached through this chain, so `halts_iff_collision` turns the halting question
into a question about the defect gas.
-/

namespace H51276
open TM

theorem into_E {c c' : Config} (h : step c = some c') (hs : c'.st = .E) : c.st = .D ∧ c.r 0 = false := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases hr : r 0 <;> simp [step, TM.step, trans, hr] at h <;> subst h <;> simp_all

theorem into_D {c c' : Config} (h : step c = some c') (hs : c'.st = .D) : (c.st = .C ∧ c.r 0 = false) ∨ (c.st = .D ∧ c.r 0 = true) := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases hr : r 0 <;> simp [step, TM.step, trans, hr] at h <;> subst h <;> simp_all

theorem into_C {c c' : Config} (h : step c = some c') (hs : c'.st = .C) : c.st = .B ∧ c.r 0 = false := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases hr : r 0 <;> simp [step, TM.step, trans, hr] at h <;> subst h <;> simp_all

/-- Three steps before any halt the machine is in the collision configuration. -/
theorem back (c c1 c2 c3 : Config) (h1 : step c = some c1) (h2 : step c1 = some c2)
    (h3 : step c2 = some c3) (h4 : step c3 = none) :
    c.st = .B ∧ c.r 0 = false ∧ c.r 1 = false ∧ c.r 2 = false ∧ c.r 3 = true := by
  rw [step_none_iff] at h4
  obtain ⟨hE, hE1⟩ := h4
  obtain ⟨hD, hD0⟩ := into_E h3 hE
  rcases into_D h2 hD with ⟨hC, hC0⟩ | ⟨hD', hD1⟩
  · obtain ⟨hB, hB0⟩ := into_C h1 hC
    obtain ⟨l, r, s⟩ := c
    simp only at hB hB0; subst hB
    simp [step, TM.step, trans, hB0] at h1; subst h1
    simp only [tail] at hC0
    simp [step, TM.step, trans, tail, hC0] at h2; subst h2
    simp only [tail] at hD0
    simp [step, TM.step, trans, tail, hD0] at h3; subst h3
    simp only [tail] at hE1
    exact ⟨rfl, hB0, hC0, hD0, hE1⟩
  · exfalso
    obtain ⟨l, r, s⟩ := c1
    simp only at hD' hD1; subst hD'
    simp [step, TM.step, trans, hD1] at h2; subst h2
    simp only [cons_zero] at hD0
    simp [step, TM.step, trans, hD0] at h3; subst h3
    simp [tail, cons] at hE1

/-- The halting collision: the head in state B steps onto the left end of a block `000` with a 1 to its right. -/
def Collision (c : Config) : Prop :=
  c.st = .B ∧ c.r 0 = false ∧ c.r 1 = false ∧ c.r 2 = false ∧ c.r 3 = true

/-- From the collision the machine halts three steps later. -/
theorem collision_halts (c : Config) (h : Collision c) : ∃ c', steps 3 c = some c' ∧ step c' = none := by
  obtain ⟨l, r, s⟩ := c
  obtain ⟨hs, h0, h1, h2, h3⟩ := h
  simp only at hs h0 h1 h2 h3; subst hs
  refine ⟨⟨cons true (cons false (cons true l)), tail (tail (tail r)), .E⟩, ?_, ?_⟩
  · simp [steps, TM.steps, TM.step, trans, h0, h1, h2, tail]
  · rw [step_none_iff]; simp [tail, h3]

/-- Splitting a defined run at any point. -/
theorem steps_split {a b : Nat} {c c'' : Config} (h : TM.steps trans (a + b) c = some c'') :
    ∃ c', TM.steps trans a c = some c' ∧ TM.steps trans b c' = some c'' := by
  induction a generalizing c with
  | zero => exact ⟨c, rfl, by simpa using h⟩
  | succ a ih =>
    have e : a + 1 + b = (a + b) + 1 := by omega
    rw [e] at h
    cases hs : TM.step trans c with
    | none => simp [TM.steps, hs] at h
    | some d =>
      rw [TM.steps_succ_of_step trans (a + b) hs] at h
      obtain ⟨c', h1, h2⟩ := ih h
      exact ⟨c', by rw [TM.steps_succ_of_step trans a hs]; exact h1, h2⟩

/-- A defined three-step run is three defined steps. -/
theorem steps3 {c c3 : Config} (h : TM.steps trans 3 c = some c3) :
    ∃ c1 c2, step c = some c1 ∧ step c1 = some c2 ∧ step c2 = some c3 := by
  cases h1 : TM.step trans c with
  | none => simp [TM.steps, h1] at h
  | some c1 =>
    rw [TM.steps_succ_of_step trans 2 h1] at h
    cases h2 : TM.step trans c1 with
    | none => simp [TM.steps, h2] at h
    | some c2 =>
      rw [TM.steps_succ_of_step trans 1 h2] at h
      cases h3 : TM.step trans c2 with
      | none => simp [TM.steps, h3] at h
      | some c3' =>
        rw [TM.steps_succ_of_step trans 0 h3] at h
        simp [TM.steps] at h; subst h
        exact ⟨c1, c2, h1, h2, h3⟩

/-- **The machine halts from blank tape if and only if its run reaches the halting collision.** -/
theorem halts_iff_collision : HaltsFromBlank ↔ ∃ n c, steps n init = some c ∧ Collision c := by
  constructor
  · rintro ⟨n, c', hn, hstop⟩
    obtain ⟨cb, hb⟩ := blank_runs_kernel
    change TM.steps trans 10000 init = some cb at hb
    change TM.steps trans n init = some c' at hn
    by_cases hlt : n < 3
    · exfalso
      have := TM.steps_halt trans hn hstop (9999 - n)
      have e : n + (9999 - n + 1) = 10000 := by omega
      rw [e] at this; rw [this] at hb; cases hb
    · obtain ⟨c, h1, h2⟩ := steps_split (a := n - 3) (b := 3) (by rw [show n - 3 + 3 = n by omega]; exact hn)
      obtain ⟨c1, c2, s1, s2, s3⟩ := steps3 h2
      exact ⟨n - 3, c, h1, back c c1 c2 c' s1 s2 s3 hstop⟩
  · rintro ⟨n, c, hn, hc⟩
    obtain ⟨c', h3, hstop⟩ := collision_halts c hc
    exact ⟨n + 3, c', TM.steps_seq trans hn h3, hstop⟩

end H51276
