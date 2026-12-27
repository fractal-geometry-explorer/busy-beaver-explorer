import FarBreaks
import Machine

/-! No halt in the first `10^400` steps (`native_decide`, about 23 minutes with compiled code; `check_far.sh`). -/

namespace H52486

open TM

def name : Breaks.S → St | .A => .A | .B => .B | .C => .C | .D => .D | .E => .E | .F => .F

theorem steps_name : ∀ (n : Nat) (c c' : Cfg Breaks.S), TM.steps Breaks.tr n c = some c' →
    TM.steps trans n ⟨c.l, c.r, name c.st⟩ = some ⟨c'.l, c'.r, name c'.st⟩
  | 0, _, _, h => by cases h; rfl
  | n + 1, ⟨l, r, q⟩, c', h => by
    unfold TM.steps at h ⊢
    have hs : TM.step trans ⟨l, r, name q⟩
        = (TM.step Breaks.tr ⟨l, r, q⟩).map fun c => ⟨c.l, c.r, name c.st⟩ := by
      unfold TM.step
      simp only
      generalize r 0 = b
      cases q <;> cases b <;> rfl
    rw [hs]
    cases h1 : TM.step Breaks.tr ⟨l, r, q⟩ with
    | none => rw [h1] at h; cases h
    | some c1 => rw [h1] at h; exact steps_name n c1 c' h

theorem far_run {i n P : Nat} (h : Breaks.far i n P = true) : ∃ c, steps P init = some c := by
  obtain ⟨c, hc⟩ := Breaks.far_ok h
  exact ⟨_, steps_name _ _ _ hc⟩

/-- **No halt from blank tape in the first `10^400` steps.** -/
theorem far_400 : ∃ c, steps (10 ^ 400) init = some c := far_run (i := 1000000) (n := 62000) (by native_decide)

#print axioms far_run
#print axioms far_400

end H52486
