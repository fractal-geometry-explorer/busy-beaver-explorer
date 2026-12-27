import SameOrbit
import TM.CarryWave

/-!
# 1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF: the digits one by one

The run follows the row of digits of `TM.CarryWave` with the wave 61 and the digits 26, 13, 9, 6.  So the machine halts iff
at some digit the first wave to arrive has size 1 (`halts_iff_first`), and each digit can be settled for all time by a
finite check.  `CarryLong.lean` has the long run.
-/

set_option autoImplicit false

namespace H141594

open TM TM.CarryWave

/-- The digits at the first start of a round, as a row. -/
def row : List (Nat × Nat) := [(26, 0), (13, 0), (9, 6)]

/-- The configuration of a macro configuration that is a gap. -/
def cfg : MS → Config
  | .gap b ls rs => H141594.gap b ls rs
  | _ => init

theorem mrun_stuck : ∀ n, mrun n .stuck = .stuck
  | 0 => rfl
  | n + 1 => mrun_stuck n

theorem steps_of_mrun : ∀ (n b : Nat) (ls rs : List Nat) (b' : Nat) (ls' rs' : List Nat),
    mrun n (.gap b ls rs) = .gap b' ls' rs' → ∃ t, n ≤ t ∧ steps t (gap b ls rs) = some (gap b' ls' rs')
  | 0, b, ls, rs, b', ls', rs', h => by cases h; exact ⟨0, Nat.le_refl _, rfl⟩
  | n + 1, b, ls, rs, b', ls', rs', h => by
    rw [mrun] at h
    cases e : mstep b ls rs with
    | halt => rw [show mnext (.gap b ls rs) = .halt from e] at h; cases mrun_halt n _ h
    | stuck => rw [show mnext (.gap b ls rs) = .stuck from e, mrun_stuck] at h; cases h
    | gap b1 l1 r1 =>
      rw [show mnext (.gap b ls rs) = .gap b1 l1 r1 from e] at h
      obtain ⟨t, h1, h2⟩ := steps_of_mrun n b1 l1 r1 b' ls' rs' h
      have := mcost_pos b rs
      exact ⟨_, by omega, steps_seq trans (mstep_sound e) h2⟩

def model : Model H141594.trans init 61 row where
  S ds := cfg (P ds)
  W a rs ps := cfg (Wv a rs ps)
  start := by
    obtain ⟨t, _, h⟩ := steps_of_mrun 90 3 [] [] _ _ _ start
    exact ⟨_, steps_seq trans init_gap h⟩
  round x rs := by
    obtain ⟨t, h1, h⟩ := steps_of_mrun 68 _ _ _ _ _ _ (cycle_prefix x rs)
    exact ⟨t - 1, by rw [show t - 1 + 1 = t by omega]; exact h⟩
  odd j y rs ps := by
    have h := w_pass (j + 2) y rs ps (by omega)
    have h1 := mstep_sound h
    simp only [show 2 * (j + 2) = 2 * j + 3 + 1 by omega, show y + (j + 2) = y + j + 1 + 1 by omega] at h1
    exact ⟨_, h1⟩
  even j y rs ps hp := by
    have h := w_stop j y rs ps fun p h => by have := hp p h; omega
    exact ⟨_, mstep_sound h⟩
  nil a ps := by simp only [cfg, Wv, gap, enc, rep_zero, cons_false_blank]
  one ps _ := halts_of_mrun 2 _ _ _ (wl_one ps)
  long a ps ha := by
    have h := rounds_gap (a / 2 - 1) (a - 2 * (a / 2 - 1)) [] (0 :: (ps ++ F5))
    rw [show a - 2 * (a / 2 - 1) + 1 + 2 * (a / 2 - 1) = a + 1 by omega] at h
    have h2 : (a / 2 - 1) * (a / 2 - 1) ≤ rcost (a / 2 - 1) (a - 2 * (a / 2 - 1) + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [← Nat.add_sub_of_le h2] at h
    exact steps_le H141594.trans h

theorem pos_row : Pos row := by
  intro p hp
  simp only [row, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> decide

/-- **The machine halts iff at some digit the first wave to arrive has size 1.** -/
theorem halts_iff_first : HaltsFromBlank ↔ ∃ n, 1 ∈ arrivals 61 row n :=
  model.halts_iff (by decide) pos_row (by simp [row])

/-- For the computed bounds. -/
theorem lasts_of_far {K B : Nat} {old : List (Nat × Nat × Nat × Nat)} {new : List (Nat × Nat)}
    (hst : old.map (fun l => (l.1, l.2.1)) = row) (h : far 61 K old new B = true) (h2 : 2 ≤ B) {t : Nat}
    (ht : t ≤ (B / 2 - 1) * (B / 2 - 1)) : ∃ e, steps t init = some e :=
  model.lasts_of_far (by decide) pos_row (by simp [row]) hst h h2 ht

/-- With the first 26 digits settled for all time by Lean's kernel: **no halt in the first 2^61 steps.** -/
theorem far_kernel : far 61 0 [(26, 0, 9, 4), (13, 0, 2, 2), (9, 6, 4, 2)]
    [(5, 4), (5, 4), (2, 2), (2, 2), (4, 4), (4, 4), (5, 5), (4, 4), (4, 4), (4, 4), (1, 1), (1, 1), (1, 1),
      (2, 2), (2, 2), (1, 1), (4, 4), (4, 4), (2, 2), (4, 4), (4, 4), (1, 1), (5, 5)] (2 ^ 32) = true := by decide +kernel

theorem kernel_lasts (t : Nat) (h : t ≤ 2 ^ 61) : ∃ e, steps t init = some e :=
  lasts_of_far (by decide) far_kernel (by decide) (Nat.le_trans h (by decide))

end H141594

#print axioms H141594.halts_iff_first
#print axioms H141594.kernel_lasts
