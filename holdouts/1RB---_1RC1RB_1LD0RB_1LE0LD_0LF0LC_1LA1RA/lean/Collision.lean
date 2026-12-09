import Machine
import Blank

/-!
# 1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA: the halting collision

The machine halts exactly when its run reaches one local configuration, the *halting collision*: the head in state D, moving left, steps onto the right end of a block `000` that has a 1 to its left (D, E and F each read a 0 and move left; A then reads the 1). This is how the head turns at the blank left end, where the cell beyond `000` is blank; a halt needs a block `000` inside the tape that the leftward head meets in phase D.
The halting transition can only be reached through this chain, so `halts_iff_collision` turns the halting question
into a question about the defect gas: does a head ever meet that block in that phase?
-/

namespace H144929
open TM

theorem into_A {c c' : Config} (h : step c = some c') (hs : c'.st = .A) : c.st = .F := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases hr : r 0 <;> simp [step, TM.step, trans, hr] at h <;> subst h <;> simp_all

theorem into_F {c c' : Config} (h : step c = some c') (hs : c'.st = .F) : c.st = .E ∧ c.r 0 = false := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases hr : r 0 <;> simp [step, TM.step, trans, hr] at h <;> subst h <;> simp_all

theorem into_E {c c' : Config} (h : step c = some c') (hs : c'.st = .E) : c.st = .D ∧ c.r 0 = false := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases hr : r 0 <;> simp [step, TM.step, trans, hr] at h <;> subst h <;> simp_all

/-- Three steps before any halt the machine is in the collision configuration. -/
theorem back (c c1 c2 c3 : Config) (h1 : step c = some c1) (h2 : step c1 = some c2)
    (h3 : step c2 = some c3) (h4 : step c3 = none) :
    c.st = .D ∧ c.r 0 = false ∧ c.l 0 = false ∧ c.l 1 = false ∧ c.l 2 = true := by
  rw [step_none_iff] at h4
  obtain ⟨hA, hA1⟩ := h4
  have hF := into_A h3 hA
  obtain ⟨hE, hE0⟩ := into_F h2 hF
  obtain ⟨hD, hD0⟩ := into_E h1 hE
  obtain ⟨l, r, s⟩ := c
  simp only at hD hD0; subst hD
  simp [step, TM.step, trans, hD0] at h1; subst h1
  simp only [cons_zero] at hE0
  simp [step, TM.step, trans, hE0] at h2; subst h2
  refine ⟨rfl, hD0, hE0, ?_, ?_⟩
  · cases hl1 : l 1 <;> simp [step, TM.step, trans, tail, hl1] at h3
    · exact hl1
    · subst h3; simp [cons] at hA1
  · cases hl1 : l 1 <;> simp [step, TM.step, trans, tail, hl1] at h3
    · subst h3; simpa [cons] using hA1
    · subst h3; simp [cons] at hA1

/-- The halting collision: the head in state D, moving left, steps onto the right end of a block `000` that has a 1 to its left (D, E and F each read a 0 and move left; A then reads the 1). This is how the head turns at the blank left end, where the cell beyond `000` is blank; a halt needs a block `000` inside the tape that the leftward head meets in phase D. -/
def Collision (c : Config) : Prop :=
  c.st = .D ∧ c.r 0 = false ∧ c.l 0 = false ∧ c.l 1 = false ∧ c.l 2 = true

/-- From the collision the machine halts three steps later. -/
theorem collision_halts (c : Config) (h : Collision c) : ∃ c', steps 3 c = some c' ∧ step c' = none := by
  obtain ⟨l, r, s⟩ := c
  obtain ⟨hs, h0, h1, h2, h3⟩ := h
  simp only at hs h0 h1 h2 h3; subst hs
  refine ⟨⟨tail (tail (tail l)), cons (l 2) (cons true (cons false (cons true (tail r)))), .A⟩, ?_, ?_⟩
  · simp [steps, TM.steps, TM.step, trans, h0, h1, h2, tail]
  · rw [step_none_iff]; simp [cons, h3]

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

end H144929
