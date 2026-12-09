import Machine
import Blank

/-!
# 1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB: the halting collision

The machine halts exactly when its run reaches one local configuration, the *halting collision*: the head in state
C, moving left, reads a 0 that has `11` to its left (C writes 0 and moves left, D reads the first 1 and moves left,
E reads the second 1 and halts). In the leftward sweep C reads 1s, so C on a 0 means the head has just crossed a
doubled 0; the collision is a doubled 0 with a doubled 1 right behind it (the block `1100`, read leftward) met in
phase C. The halting transition can only be reached through this chain, so `halts_iff_collision` turns the halting
question into a question about the defect gas.
-/

namespace H138104
open TM

theorem into_E {c c' : Config} (h : step c = some c') (hs : c'.st = .E) : c.st = .D ∧ c.r 0 = true := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases hr : r 0 <;> simp [step, TM.step, trans, hr] at h <;> subst h <;> simp_all

theorem into_D {c c' : Config} (h : step c = some c') (hs : c'.st = .D) : (c.st = .C ∧ c.r 0 = false) ∨ (c.st = .B ∧ c.r 0 = true) ∨ (c.st = .F ∧ c.r 0 = false) := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases hr : r 0 <;> simp [step, TM.step, trans, hr] at h <;> subst h <;> simp_all

/-- Two steps before any halt the machine is in the collision configuration. -/
theorem back (c c1 c2 : Config) (h1 : step c = some c1) (h2 : step c1 = some c2) (h3 : step c2 = none) :
    c.st = .C ∧ c.r 0 = false ∧ c.l 0 = true ∧ c.l 1 = true := by
  rw [step_none_iff] at h3
  obtain ⟨hE, hE1⟩ := h3
  obtain ⟨hD, hD1⟩ := into_E h2 hE
  obtain ⟨l, r, s⟩ := c
  rcases into_D h1 hD with ⟨hs, h0⟩ | ⟨hs, h0⟩ | ⟨hs, h0⟩ <;> simp only at hs h0 <;> subst hs
  · simp [step, TM.step, trans, h0] at h1; subst h1
    simp only [cons_zero] at hD1
    simp [step, TM.step, trans, hD1] at h2; subst h2
    exact ⟨rfl, h0, hD1, by simpa [tail, cons] using hE1⟩
  · exfalso
    simp [step, TM.step, trans, h0] at h1; subst h1
    simp only [tail] at hD1
    simp [step, TM.step, trans, tail, hD1] at h2; subst h2
    simp [cons] at hE1
  · exfalso
    simp [step, TM.step, trans, h0] at h1; subst h1
    simp only [tail] at hD1
    simp [step, TM.step, trans, tail, hD1] at h2; subst h2
    simp [cons] at hE1

/-- The halting collision: the head in state C reads a 0 with `11` to its left. -/
def Collision (c : Config) : Prop :=
  c.st = .C ∧ c.r 0 = false ∧ c.l 0 = true ∧ c.l 1 = true

/-- From the collision the machine halts two steps later. -/
theorem collision_halts (c : Config) (h : Collision c) : ∃ c', steps 2 c = some c' ∧ step c' = none := by
  obtain ⟨l, r, s⟩ := c
  obtain ⟨hs, h0, h1, h2⟩ := h
  simp only at hs h0 h1 h2; subst hs
  refine ⟨⟨tail (tail l), cons (l 1) (cons false (cons false (tail r))), .E⟩, ?_, ?_⟩
  · simp [steps, TM.steps, TM.step, trans, h0, h1, tail]
  · rw [step_none_iff]; simp [cons, h2]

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

/-- A defined two-step run is two defined steps. -/
theorem steps2 {c c2 : Config} (h : TM.steps trans 2 c = some c2) :
    ∃ c1, step c = some c1 ∧ step c1 = some c2 := by
  cases h1 : TM.step trans c with
  | none => simp [TM.steps, h1] at h
  | some c1 =>
    rw [TM.steps_succ_of_step trans 1 h1] at h
    cases h2 : TM.step trans c1 with
    | none => simp [TM.steps, h2] at h
    | some c2' =>
      rw [TM.steps_succ_of_step trans 0 h2] at h
      simp [TM.steps] at h; subst h
      exact ⟨c1, h1, h2⟩

/-- **The machine halts from blank tape if and only if its run reaches the halting collision.** -/
theorem halts_iff_collision : HaltsFromBlank ↔ ∃ n c, steps n init = some c ∧ Collision c := by
  constructor
  · rintro ⟨n, c', hn, hstop⟩
    obtain ⟨cb, hb⟩ := blank_runs_kernel
    change TM.steps trans 10000 init = some cb at hb
    change TM.steps trans n init = some c' at hn
    by_cases hlt : n < 2
    · exfalso
      have := TM.steps_halt trans hn hstop (9999 - n)
      have e : n + (9999 - n + 1) = 10000 := by omega
      rw [e] at this; rw [this] at hb; cases hb
    · obtain ⟨c, h1, h2⟩ := steps_split (a := n - 2) (b := 2) (by rw [show n - 2 + 2 = n by omega]; exact hn)
      obtain ⟨c1, s1, s2⟩ := steps2 h2
      exact ⟨n - 2, c, h1, back c c1 c' s1 s2 hstop⟩
  · rintro ⟨n, c, hn, hc⟩
    obtain ⟨c', h3, hstop⟩ := collision_halts c hc
    exact ⟨n + 2, c', TM.steps_seq trans hn h3, hstop⟩

end H138104
