import Wave
import TM.CarryWave

/-!
# 1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF: the digits one by one

The run follows the row of digits of `TM.CarryWave` with the wave 61 and the digits 26, 13, 9, 6.  So the machine halts iff
at some digit the first wave to arrive has size 1 (`halts_iff_first`), and each digit can be settled for all time by a
finite check.  `CarryLong.lean` has the long run.
-/

set_option autoImplicit false

namespace H141118

open TM TM.CarryWave

/-- The digits at the first start of a round, as a row. -/
def row : List (Nat × Nat) := [(26, 0), (13, 0), (9, 6)]

theorem zigs_long (i : Nat) : ∀ (p n r : Nat) (L R : Tape),
    ∃ t, i * i ≤ t ∧ steps t (Z p (n + 2 * i) r L R) = some (Z (p + i) n (r + i) L R) := by
  induction i with
  | zero => intro p n r L R; exact ⟨0, Nat.le_refl _, rfl⟩
  | succ i ih =>
    intro p n r L R
    obtain ⟨t, h1, h2⟩ := ih (p + 1) n (r + 1) L R
    rw [show p + 1 + i = p + (i + 1) by omega, show r + 1 + i = r + (i + 1) by omega] at h2
    have e : (i + 1) * (i + 1) = i * i + 2 * i + 1 := by rw [Nat.succ_mul, Nat.mul_succ]; omega
    rw [show n + 2 * (i + 1) = (n + 2 * i) + 2 by omega, e]
    cases hm : n + 2 * i with
    | zero =>
      rw [hm] at h2
      exact ⟨_, by omega, steps_seq H141118.trans (zigB p r L R) h2⟩
    | succ q =>
      rw [hm] at h2
      exact ⟨_, by omega, steps_seq H141118.trans (zigA p r q L R) h2⟩

def model : Model H141118.trans init 61 row where
  S := S0
  W := W
  start := ⟨_, start'⟩
  round x rs := ⟨_, cycle' x rs⟩
  odd j y rs ps := W_odd j y rs ps
  even j y rs ps hp := W_even j y rs ps hp
  nil := W_nil
  one := W_one_halts
  long a ps ha := by
    rw [W_nil]
    obtain ⟨n, hn⟩ := w2z' (a - 2) 0 (LT []) (RT ps)
    obtain ⟨t, h1, h2⟩ := zigs_long (a / 2 - 1) 1 (a % 2) 1 (LT []) (RT ps)
    rw [show a % 2 + 2 * (a / 2 - 1) = a - 2 by omega] at h2
    have h := steps_seq H141118.trans hn h2
    rw [show a - 2 + 2 = a by omega, show n + t = (a / 2 - 1) * (a / 2 - 1) + (n + t - (a / 2 - 1) * (a / 2 - 1)) by omega] at h
    exact steps_le H141118.trans h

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

end H141118

#print axioms H141118.halts_iff_first
#print axioms H141118.kernel_lasts
