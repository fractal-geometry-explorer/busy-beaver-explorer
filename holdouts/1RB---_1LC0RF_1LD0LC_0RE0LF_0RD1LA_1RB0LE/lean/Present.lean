import Epochs

/-!
# From blank tape to the end of the present counter

`first_wall` (compiled evaluation, `native_decide`): after 4,492,849 steps from blank tape the machine is at the fresh wall
`flat l0 e0`, behind one copy of the block.  Everything after that is `present_counter`, checked by the kernel alone.
-/

namespace H30773.Signals

open TM

/-- Equal up to blank cells at the end. -/
def eqz : List Bool → List Bool → Bool
  | [], [] => true
  | [], b :: w => !b && eqz [] w
  | a :: v, [] => !a && eqz v []
  | a :: v, b :: w => a == b && eqz v w

theorem eqz_sound : ∀ v w : List Bool, eqz v w = true → app v blank = app w blank
  | [], [], _ => rfl
  | [], b :: w, h => by
    simp only [eqz, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [app_cons, h.1, ← eqz_sound [] w h.2, app_nil, cons_false_blank]
  | a :: v, [], h => by
    simp only [eqz, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [app_cons, h.1, eqz_sound v [] h.2, app_nil, cons_false_blank]
  | a :: v, b :: w, h => by
    simp only [eqz, Bool.and_eq_true, beq_iff_eq] at h
    rw [app_cons, app_cons, h.1, eqz_sound v w h.2]

/-- The run from blank tape is at the fresh wall after n steps. -/
def atWall (n : Nat) : Bool :=
  match fsteps n (FCfg.blank .A) with
  | some c => eqz c.l [] && eqz c.r (false :: [false, true, true, false, true] ++ flat l0 e0) && decide (c.st = .C)
  | none => false

theorem atWall_sound (n : Nat) (h : atWall n = true) : steps n init = some (wall 1 (app (flat l0 e0) blank)) := by
  unfold atWall at h
  split at h
  case h_1 c hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have e := blank_reaches H30773.trans hc
    rw [show init = blankCfg .A from rfl, steps, e]
    unfold FCfg.toCfg
    rw [eqz_sound _ _ h1, eqz_sound _ _ h2, h3, app_append]
    rfl
  case h_2 => simp at h

/-- The fresh wall, after 4,492,849 steps from blank tape. -/
theorem first_wall : steps 4492849 init = some (wall 1 (app (flat l0 e0) blank)) :=
  atWall_sound _ (by native_decide)

/-- **The end of the present counter**, in the run from blank tape. -/
theorem reaches_end : ∃ m, 69835472094403210643089976079194126445768 ≤ m ∧
    steps m init = some (wall (1 + 57868270494902623468) (app wEnd blank)) := by
  obtain ⟨m, hm, e⟩ := present_counter 1 blank
  exact ⟨4492849 + m, by omega, steps_seq trans first_wall e⟩

/-- **No halt from blank tape in the first 6.9·10^40 steps.** -/
theorem no_halt_before (n : Nat) (hn : n ≤ 69835472094403210643089976079194126445768) : ∃ c, steps n init = some c := by
  obtain ⟨m, hm, e⟩ := reaches_end
  exact steps_le trans (b := m - n) (by rw [show n + (m - n) = m by omega]; exact e)

end H30773.Signals
