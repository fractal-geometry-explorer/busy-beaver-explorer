import Machine

/-!
# 1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---: one rebuild as a step on one number, for all sizes

Left of the head the tape spells a binary counter of `L` bits (`dl L v`, value `v`, lowest bit nearest the head, `1 b`
for each bit, `1 1` at the end); right of the head it spells a second one, one bit per five cells (`rm n z R`).  One
round trip adds 1 to both (`inc`).  When the left counter is full it starts again from 0 and the right one is pushed one
cell out of step (`over`); the machine then eats bits of the right number `Z` until the two are in step again.

`next (L, Z)` is that whole rebuild.  It reads the base-4 digits of `Z`, lowest first, up to the first digit 2 or 3, and
`epoch` proves it for every `L` and `Z`; if `Z` has no digit 2 or 3 it has no value (`next_none_iff`).  So:

* `halts_needs_low`: if the machine halts from blank tape, some number of the orbit of `(6, 61)` under `next` has only
  the digits 0 and 1 in base 4.  (Not the other way round: from such a number the machine may also go on.)
* `far_run`: a machine-checked bound from the numbers of the orbit alone.
-/

namespace H95121

open TM

/-- A run of at least `t` steps. -/
def Run (t : Nat) (c d : Config) : Prop := ∃ n, t ≤ n ∧ steps n c = some d

theorem Run.trans {a b : Nat} {c d e : Config} (h₁ : Run a c d) (h₂ : Run b d e) : Run (a + b) c e := by
  obtain ⟨n, hn, h₁⟩ := h₁
  obtain ⟨m, hm, h₂⟩ := h₂
  exact ⟨n + m, by omega, steps_seq _ h₁ h₂⟩

theorem Run.le {a b : Nat} {c d : Config} (h : Run a c d) (hb : b ≤ a) : Run b c d := by
  obtain ⟨n, hn, h⟩ := h
  exact ⟨n, by omega, h⟩

theorem Run.refl (c : Config) : Run 0 c c := ⟨0, Nat.le_refl _, rfl⟩

theorem run_of {n : Nat} {c d : Config} (h : steps n c = some d) : Run 0 c d := ⟨n, Nat.zero_le _, h⟩

theorem run1 {n : Nat} {c d : Config} (h : steps (n + 1) c = some d) : Run 1 c d := ⟨n + 1, by omega, h⟩

/-! ## The two counters -/

/-- The left counter: `n` bits of value `v`, lowest first, `1 b` each, then `1 1` and blank tape. -/
def dl : Nat → Nat → Tape
  | 0, _ => cons true (cons true blank)
  | n + 1, v => cons true (cons (v % 2 == 1) (dl n (v / 2)))

/-- `dl` without its first cell. -/
def dt : Nat → Nat → Tape
  | 0, _ => cons true blank
  | n + 1, v => cons (v % 2 == 1) (dl n (v / 2))

theorem dl_eq (n v : Nat) : dl n v = cons true (dt n v) := by cases n <;> rfl

/-- The right counter: `n` bits in five cells each, `b 0 0 0 0`, then one more bit in one cell, then `R`. -/
def rm : Nat → Nat → Tape → Tape
  | 0, z, R => cons (z % 2 == 1) R
  | n + 1, z, R => cons (z % 2 == 1) (cons false (cons false (cons false (cons false (rm n (z / 2) R)))))

theorem even_bit (y : Nat) : (2 * y % 2 == 1) = false := by simp
theorem odd_bit (y : Nat) : ((2 * y + 1) % 2 == 1) = true := by
  have : (2 * y + 1) % 2 = 1 := by omega
  simp [this]
theorem even_half (y : Nat) : 2 * y / 2 = y := by omega
theorem odd_half (y : Nat) : (2 * y + 1) / 2 = y := by omega

theorem dl_even (n y : Nat) : dl (n + 1) (2 * y) = cons true (cons false (dl n y)) := by
  simp only [dl, even_bit, even_half]
theorem dl_odd (n y : Nat) : dl (n + 1) (2 * y + 1) = cons true (cons true (dl n y)) := by
  simp only [dl, odd_bit, odd_half]
theorem dt_even (n y : Nat) : dt (n + 1) (2 * y) = cons false (dl n y) := by simp only [dt, even_bit, even_half]
theorem dt_odd (n y : Nat) : dt (n + 1) (2 * y + 1) = cons true (dl n y) := by simp only [dt, odd_bit, odd_half]
theorem rm_even (n y : Nat) (R : Tape) :
    rm (n + 1) (2 * y) R = cons false (cons false (cons false (cons false (cons false (rm n y R))))) := by
  simp only [rm, even_bit, even_half]
theorem rm_odd (n y : Nat) (R : Tape) :
    rm (n + 1) (2 * y + 1) R = cons true (cons false (cons false (cons false (cons false (rm n y R))))) := by
  simp only [rm, odd_bit, odd_half]

/-- The way out: the head in C adds 1 to the right counter and comes back in D. -/
theorem scanR : ∀ (n z : Nat) (a : Bool) (l R : Tape), z + 1 < 2 ^ (n + 1) →
    Run 1 ⟨cons a l, rm n z R, .C⟩ ⟨l, cons a (rm n (z + 1) R), .D⟩
  | 0, z, a, l, R, h => by
    have : z = 0 := by omega
    subst this
    exact run1 (n := 0) rfl
  | n + 1, z, a, l, R, h => by
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz
    · obtain ⟨y, rfl⟩ : ∃ y, z = 2 * y := ⟨z / 2, by omega⟩
      rw [rm_even, rm_odd]
      exact run1 (n := 0) rfl
    · obtain ⟨y, rfl⟩ : ∃ y, z = 2 * y + 1 := ⟨z / 2, by omega⟩
      rw [rm_odd, show 2 * y + 1 + 1 = 2 * (y + 1) by omega, rm_even]
      have h' : y + 1 < 2 ^ (n + 1) := by rw [Nat.pow_succ] at h; omega
      have h₁ : Run 0 ⟨cons a l, cons true (cons false (cons false (cons false (cons false (rm n y R))))), .C⟩
          ⟨cons true (cons true (cons true (cons true (cons true (cons a l))))), rm n y R, .C⟩ := run_of (n := 5) rfl
      have h₂ := scanR n y true (cons true (cons true (cons true (cons true (cons a l))))) R h'
      have h₃ : Run 0 ⟨cons true (cons true (cons true (cons true (cons a l)))), cons true (rm n (y + 1) R), .D⟩
          ⟨l, cons a (cons false (cons false (cons false (cons false (cons false (rm n (y + 1) R)))))), .D⟩ :=
        run_of (n := 5) rfl
      exact ((h₁.trans h₂).trans h₃).le (by omega)

/-- The way back: the head in B adds 1 to the left counter. -/
theorem incL : ∀ (n v : Nat) (R : Tape), v + 1 < 2 ^ n →
    Run 0 ⟨dt n v, cons true (cons true R), .B⟩ ⟨cons false (dl n (v + 1)), R, .C⟩
  | 0, v, R, h => by omega
  | n + 1, v, R, h => by
    rcases Nat.mod_two_eq_zero_or_one v with hv | hv
    · obtain ⟨y, rfl⟩ : ∃ y, v = 2 * y := ⟨v / 2, by omega⟩
      rw [dt_even, dl_odd]
      exact run_of (n := 4) rfl
    · obtain ⟨y, rfl⟩ : ∃ y, v = 2 * y + 1 := ⟨v / 2, by omega⟩
      rw [dt_odd, show 2 * y + 1 + 1 = 2 * (y + 1) by omega, dl_even, dl_eq n y]
      have h' : y + 1 < 2 ^ n := by rw [Nat.pow_succ] at h; omega
      have h₁ : Run 0 ⟨cons true (cons true (dt n y)), cons true (cons true R), .B⟩
          ⟨dt n y, cons true (cons true (cons true (cons true R))), .B⟩ := run_of (n := 2) rfl
      have h₂ := incL n y (cons true (cons true R)) h'
      have h₃ : Run 0 ⟨cons false (dl n (y + 1)), cons true (cons true R), .C⟩
          ⟨cons false (cons true (cons false (dl n (y + 1)))), R, .C⟩ := run_of (n := 2) rfl
      exact (h₁.trans h₂).trans h₃

/-- The way back over a full left counter: it starts again from 0, and one 1 is left before the right one. -/
theorem overL : ∀ (n : Nat) (R : Tape),
    Run 0 ⟨dt n (2 ^ n - 1), cons true (cons true R), .B⟩ ⟨cons false (dl n 0), cons true R, .C⟩
  | 0, R => run_of (n := 5) rfl
  | n + 1, R => by
    have e : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega
    rw [e, dt_odd, dl_eq n (2 ^ n - 1)]
    have h₁ : Run 0 ⟨cons true (cons true (dt n (2 ^ n - 1))), cons true (cons true R), .B⟩
        ⟨dt n (2 ^ n - 1), cons true (cons true (cons true (cons true R))), .B⟩ := run_of (n := 2) rfl
    have h₂ := overL n (cons true (cons true R))
    have h₃ : Run 0 ⟨cons false (dl n 0), cons true (cons true (cons true R)), .C⟩
        ⟨cons false (dl (n + 1) (2 * 0)), cons true R, .C⟩ := by rw [dl_even]; exact run_of (n := 2) rfl
    exact (h₁.trans h₂).trans h₃

/-- One round trip adds 1 to both counters. -/
theorem inc (n v m z : Nat) (R : Tape) (hv : v + 1 < 2 ^ n) (hz : z + 1 < 2 ^ (m + 1)) :
    Run 1 ⟨cons false (dl n v), rm m z R, .C⟩ ⟨cons false (dl n (v + 1)), rm m (z + 1) R, .C⟩ := by
  have h₁ := scanR m z false (dl n v) R hz
  have h₂ : Run 0 ⟨dl n v, cons false (rm m (z + 1) R), .D⟩ ⟨dt n v, cons true (cons true (rm m (z + 1) R)), .B⟩ := by
    rw [dl_eq]; exact run_of (n := 1) rfl
  exact (h₁.trans h₂).trans (incL n v _ hv)

/-- Any number of round trips. -/
theorem incs (n m : Nat) (R : Tape) : ∀ (j v z : Nat), v + j < 2 ^ n → z + j < 2 ^ (m + 1) →
    Run j ⟨cons false (dl n v), rm m z R, .C⟩ ⟨cons false (dl n (v + j)), rm m (z + j) R, .C⟩
  | 0, _, _, _, _ => Run.refl _
  | j + 1, v, z, hv, hz => by
    have h₁ := inc n v m z R (by omega) (by omega)
    have h₂ := incs n m R j (v + 1) (z + 1) (by omega) (by omega)
    rw [show v + 1 + j = v + (j + 1) by omega, show z + 1 + j = z + (j + 1) by omega] at h₂
    exact (h₁.trans h₂).le (by omega)

/-- The round trip at which the left counter is full. -/
theorem over (n m z : Nat) (R : Tape) (hz : z + 1 < 2 ^ (m + 1)) :
    Run 1 ⟨cons false (dl n (2 ^ n - 1)), rm m z R, .C⟩ ⟨cons false (dl n 0), cons true (rm m (z + 1) R), .C⟩ := by
  have h₁ := scanR m z false (dl n (2 ^ n - 1)) R hz
  have h₂ : Run 0 ⟨dl n (2 ^ n - 1), cons false (rm m (z + 1) R), .D⟩
      ⟨dt n (2 ^ n - 1), cons true (cons true (rm m (z + 1) R)), .B⟩ := by
    rw [dl_eq]; exact run_of (n := 1) rfl
  exact (h₁.trans h₂).trans (overL n _)

/-! ## The right number in front of blank tape -/

/-- The number `z` in five-cell groups, then blank tape. -/
def dr (z : Nat) : Tape := rm z z blank

theorem rm_zero_blank : ∀ n, rm n 0 blank = blank
  | 0 => cons_false_blank
  | n + 1 => by
    rw [show (0 : Nat) = 2 * 0 from rfl, rm_even, rm_zero_blank n]
    simp only [cons_false_blank]

/-- Groups above the number are blank tape already. -/
theorem rm_blank_congr : ∀ (n m z : Nat), z < 2 ^ (n + 1) → z < 2 ^ (m + 1) → rm n z blank = rm m z blank
  | 0, 0, _, _, _ => rfl
  | 0, m + 1, z, h, _ => by
    have hz : z = 2 * 0 ∨ z = 2 * 0 + 1 := by omega
    rcases hz with rfl | rfl
    · exact (rm_zero_blank 0).trans (rm_zero_blank (m + 1)).symm
    · rw [rm_odd, rm_zero_blank]; simp only [cons_false_blank]; rfl
  | n + 1, 0, z, _, h => by
    have hz : z = 2 * 0 ∨ z = 2 * 0 + 1 := by omega
    rcases hz with rfl | rfl
    · exact (rm_zero_blank (n + 1)).trans (rm_zero_blank 0).symm
    · rw [rm_odd, rm_zero_blank]; simp only [cons_false_blank]; rfl
  | n + 1, m + 1, z, h, h' => by
    have := rm_blank_congr n m (z / 2) (by rw [Nat.pow_succ] at h; omega) (by rw [Nat.pow_succ] at h'; omega)
    simp only [rm, this]

theorem lt_pow (z : Nat) : z < 2 ^ (z + 1) := Nat.lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by omega) (by omega))

theorem dr_eq {n z : Nat} (h : z < 2 ^ (n + 1)) : rm n z blank = dr z := rm_blank_congr n z z h (lt_pow z)

theorem dr_zero : dr 0 = blank := rm_zero_blank 0

theorem dr_even (y : Nat) : dr (2 * y) = cons false (cons false (cons false (cons false (cons false (dr y))))) := by
  rw [← dr_eq (n := 2 * y + 1) (z := 2 * y) (Nat.lt_trans (lt_pow _) (Nat.pow_lt_pow_right (by omega) (by omega))),
    rm_even, dr_eq (Nat.lt_of_le_of_lt (by omega) (lt_pow (2 * y)))]

theorem dr_odd (y : Nat) : dr (2 * y + 1) = cons true (cons false (cons false (cons false (cons false (dr y))))) := by
  rw [← dr_eq (n := 2 * y + 1 + 1) (z := 2 * y + 1)
      (Nat.lt_trans (lt_pow _) (Nat.pow_lt_pow_right (by omega) (by omega))),
    rm_odd, dr_eq (Nat.lt_of_le_of_lt (by omega) (lt_pow (2 * y + 1)))]

/-- From two counters in step to the next time the left one is full: at least `2^L - v` steps. -/
theorem fill (L v z : Nat) (hv : v < 2 ^ L) :
    Run (2 ^ L - v) ⟨cons false (dl L v), dr z, .C⟩ ⟨cons false (dl L 0), cons true (dr (z + (2 ^ L - v))), .C⟩ := by
  have hb := lt_pow (z + (2 ^ L - v))
  have h₁ := incs L (z + (2 ^ L - v)) blank (2 ^ L - v - 1) v z (by omega) (by omega)
  have h₂ := over L (z + (2 ^ L - v)) (z + (2 ^ L - v - 1)) blank (by omega)
  rw [show v + (2 ^ L - v - 1) = 2 ^ L - 1 by omega] at h₁
  rw [show z + (2 ^ L - v - 1) + 1 = z + (2 ^ L - v) by omega, dr_eq hb] at h₂
  rw [dr_eq (Nat.lt_of_le_of_lt (by omega) hb)] at h₁
  exact (h₁.trans h₂).le (by omega)

/-! ## Eating the right number -/

theorem pairs (R : Tape) : ∀ (j : Nat) (l : Tape),
    Run 0 ⟨l, rep j [true, true] R, .C⟩ ⟨rep j [false, true] l, R, .C⟩ := by
  intro j l
  have c : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, true] R, .C⟩ = some ⟨app [] (app [false, true] L), R, .C⟩ :=
    fun _ _ => rfl
  exact run_of (cross_r trans c j l R)

theorem left_ones (l R : Tape) (j : Nat) :
    Run 0 ⟨rep j [true] (cons false l), cons true R, .B⟩ ⟨cons true l, rep (j + 1) [true] R, .C⟩ := by
  have c : ∀ L R : Tape, steps 1 ⟨app [true] L, app [true] R, .B⟩ = some ⟨L, app [true] (app [true] R), .B⟩ :=
    fun _ _ => rfl
  have h₁ : Run 0 _ _ := run_of (cross_l trans c j (cons false l) R)
  have h₂ : Run 0 ⟨cons false l, app [true] (rep j [true] R), .B⟩ ⟨cons true l, app [true] (rep j [true] R), .C⟩ :=
    run_of (n := 2) rfl
  exact h₁.trans h₂

/-- `k` groups holding 1, crossed to the right. -/
theorem cross_full (R : Tape) : ∀ (k : Nat) (l : Tape),
    Run 0 ⟨l, rm k (2 ^ (k + 1) - 1) R, .C⟩ ⟨rep (5 * k) [true] l, cons true R, .C⟩
  | 0, l => Run.refl _
  | k + 1, l => by
    have e : 2 ^ (k + 1 + 1) - 1 = 2 * (2 ^ (k + 1) - 1) + 1 := by
      have := Nat.two_pow_pos (k + 1); rw [Nat.pow_succ 2 (k + 1)]; omega
    rw [e, rm_odd]
    have h₁ : Run 0 ⟨l, cons true (cons false (cons false (cons false (cons false (rm k (2 ^ (k + 1) - 1) R))))), .C⟩
        ⟨rep 5 [true] l, rm k (2 ^ (k + 1) - 1) R, .C⟩ := run_of (n := 5) rfl
    have h₂ := cross_full R k (rep 5 [true] l)
    rw [← rep_add, show 5 * k + 5 = 5 * (k + 1) by omega] at h₂
    exact h₁.trans h₂

/-- Zero bits below the number `x` in the left counter. -/
theorem dl_shift : ∀ (a n x : Nat), dl (n + a) (2 ^ a * x) = rep a [true, false] (dl n x)
  | 0, n, x => by simp
  | a + 1, n, x => by
    rw [← Nat.add_assoc, show 2 ^ (a + 1) * x = 2 * (2 ^ a * x) by rw [Nat.pow_succ]; ac_rfl, dl_even, dl_shift a n x]
    rfl

theorem rot (a : Nat) (l : Tape) : rep (a + 1) [false, true] (cons true l)
    = cons false (rep a [true, false] (cons true (cons true l))) := by
  have := rep_rotate a [false] [true, false] [false, true] rfl (cons true (cons true l))
  rw [show cons false (rep a [true, false] (cons true (cons true l)))
    = app [false] (rep a [true, false] (cons true (cons true l))) from rfl, this]
  exact (rep_app_comm a [false, true] (cons true l)).symm

theorem ones_pairs (j : Nat) (R : Tape) : rep (2 * j) [true] R = rep j [true, true] R := by
  induction j with
  | zero => rfl
  | succ j ih => rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]; simp only [rep_succ, ih]; rfl

/-- Four 0s, `k` empty groups and a 1: the two counters run on for `2^(k+1) - 1` round trips, then the `5k + 5` cells
become 1s and the head walks over them in pairs. -/
theorem gap (L v k : Nat) (T : Tape) (hv : v + 2 ^ (k + 1) ≤ 2 ^ L) :
    Run 0 ⟨cons false (dl L v), rm k 0 (cons false (cons false (cons false (cons true T)))), .C⟩
      ⟨cons true (dl L (v + (2 ^ (k + 1) - 1))), rep (5 * k + 5) [true] T, .C⟩ := by
  have hp := Nat.two_pow_pos (k + 1)
  have h₁ := incs L k (cons false (cons false (cons false (cons true T)))) (2 ^ (k + 1) - 1) v 0 (by omega) (by omega)
  rw [Nat.zero_add] at h₁
  have h₂ := cross_full (cons false (cons false (cons false (cons true T)))) k
    (cons false (dl L (v + (2 ^ (k + 1) - 1))))
  have h₃ : Run 0 ⟨rep (5 * k) [true] (cons false (dl L (v + (2 ^ (k + 1) - 1)))),
        cons true (cons false (cons false (cons false (cons true T)))), .C⟩
      ⟨rep (5 * k + 4) [true] (cons false (dl L (v + (2 ^ (k + 1) - 1)))), cons true T, .B⟩ := by
    rw [show 5 * k + 4 = 4 + 5 * k by omega, rep_add]; exact run_of (n := 4) rfl
  exact ((((h₁.trans h₂).trans h₃)).trans (left_ones _ _ _)).le (by omega)

/-- `k` even: after the pairs one 1 is left, the lowest bit of the right number, and the counters are in step. -/
theorem gap_even (L v m : Nat) (T : Tape) (hv : v + 2 ^ (2 * m + 1) ≤ 2 ^ L) :
    Run 0 ⟨cons false (dl L v), rm (2 * m) 0 (cons false (cons false (cons false (cons true T)))), .C⟩
      ⟨cons false (dl (L + 1 + (5 * m + 1)) (2 ^ (5 * m + 1) * (2 * (v + (2 ^ (2 * m + 1) - 1)) + 1))), cons true T, .C⟩ := by
  have h₁ := gap L v (2 * m) T hv
  rw [show 5 * (2 * m) + 5 = 2 * (5 * m + 2) + 1 by omega, rep_add, ones_pairs] at h₁
  have h₂ := h₁.trans (pairs _ _ _)
  rw [rot, ← dl_odd, ← dl_shift] at h₂
  exact h₂

/-- `k` odd: the pairs use up all the 1s, and the next gap of the right number follows. -/
theorem gap_odd (L v m : Nat) (T : Tape) (hv : v + 2 ^ (2 * m + 2) ≤ 2 ^ L) :
    Run 0 ⟨cons false (dl L v), rm (2 * m + 1) 0 (cons false (cons false (cons false (cons true T)))), .C⟩
      ⟨cons false (dl (L + 1 + (5 * m + 4)) (2 ^ (5 * m + 4) * (2 * (v + (2 ^ (2 * m + 2) - 1)) + 1))), T, .C⟩ := by
  have h₁ := gap L v (2 * m + 1) T hv
  rw [show 5 * (2 * m + 1) + 5 = 2 * (5 * m + 5) by omega, ones_pairs] at h₁
  have h₂ := h₁.trans (pairs _ _ _)
  rw [rot, ← dl_odd, ← dl_shift] at h₂
  exact h₂

/-- The right number `2^k (2t + 1)` behind four 0s. -/
theorem dr_gap (t : Nat) : ∀ k, app [false, false, false, false] (dr (2 ^ k * (2 * t + 1)))
    = rm k 0 (cons false (cons false (cons false (cons true (app [false, false, false, false] (dr t))))))
  | 0 => by rw [Nat.pow_zero, Nat.one_mul, dr_odd]; rfl
  | k + 1 => by
    rw [show 2 ^ (k + 1) * (2 * t + 1) = 2 * (2 ^ k * (2 * t + 1)) by rw [Nat.pow_succ]; ac_rfl, dr_even]
    have ih := dr_gap t k
    show cons false (cons false (cons false (cons false (cons false (app [false, false, false, false]
      (dr (2 ^ k * (2 * t + 1)))))))) = _
    rw [ih]
    exact (rm_even k 0 _).symm

/-! ## The map -/

/-- The number of factors 2 of `s` (`fuel` at least `s`). -/
def tz : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, s => if s % 2 = 1 then 0 else tz f (s / 2) + 1

/-- Eating the right number `s` with the left counter at `(L, v)`: the counters when they are in step again,
`(L', v', z')`, or `none` if the number runs out. -/
def eat : Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat)
  | 0, _, _, _ => none
  | f + 1, L, v, s =>
    let k := tz s s
    let m := k / 2
    let t := s / 2 ^ (k + 1)
    let w := 2 * (v + (2 ^ (k + 1) - 1)) + 1
    if k % 2 = 0 then some (L + 1 + (5 * m + 1), 2 ^ (5 * m + 1) * w, 2 * t + 1)
    else if t = 0 then none
    else eat f (L + 1 + (5 * m + 4)) (2 ^ (5 * m + 4) * w) t

/-- One rebuild and the count up to the next one. -/
def next (s : Nat × Nat) : Option (Nat × Nat) :=
  match eat (s.2 / 2) (s.1 + 1) 0 (s.2 / 2) with
  | none => none
  | some (L, v, z) => some (L, z + (2 ^ L - v))

/-- The tape of `(L, Z)`: the left counter has just started again from 0. -/
def conf (s : Nat × Nat) : Config := ⟨cons false (dl s.1 0), cons true (dr s.2), .C⟩

/-- What every `(L, Z)` of the orbit satisfies. -/
def Good (s : Nat × Nat) : Prop := s.2 % 2 = 1 ∧ 3 ≤ s.2 ∧ s.2 < 2 ^ (s.1 + 1)

/-- Only the digits 0 and 1 in base 4. -/
def Low (Z : Nat) : Prop := ∀ i, Z / 4 ^ i % 4 ≤ 1

theorem tz_spec : ∀ (f s : Nat), 0 < s → s ≤ f → ∃ t, s = 2 ^ tz f s * (2 * t + 1)
  | 0, s, h, h' => by omega
  | f + 1, s, h, h' => by
    unfold tz
    split
    · exact ⟨s / 2, by rw [Nat.pow_zero]; omega⟩
    · obtain ⟨t, ht⟩ := tz_spec f (s / 2) (by omega) (by omega)
      refine ⟨t, ?_⟩
      rw [Nat.pow_succ, Nat.mul_right_comm, ← ht]; omega

theorem low_step (y d : Nat) (hd : d < 4) : Low (4 * y + d) ↔ d ≤ 1 ∧ Low y := by
  constructor
  · intro h
    refine ⟨by have := h 0; rw [Nat.pow_zero, Nat.div_one] at this; omega, fun i => ?_⟩
    have := h (i + 1)
    rwa [Nat.pow_succ, Nat.mul_comm (4 ^ i), ← Nat.div_div_eq_div_mul, show (4 * y + d) / 4 = y by omega] at this
  · rintro ⟨h₁, h₂⟩ i
    cases i with
    | zero => rw [Nat.pow_zero, Nat.div_one]; omega
    | succ i =>
      have := h₂ i
      rwa [Nat.pow_succ, Nat.mul_comm (4 ^ i), ← Nat.div_div_eq_div_mul, show (4 * y + d) / 4 = y by omega]

theorem low_shift (y : Nat) : ∀ m, Low (4 ^ m * y) ↔ Low y
  | 0 => by simp
  | m + 1 => by
    have e : 4 ^ (m + 1) * y = 4 * (4 ^ m * y) + 0 := by rw [Nat.pow_succ]; simp only [Nat.add_zero]; ac_rfl
    rw [e, low_step _ 0 (by omega), low_shift y m]
    simp

theorem low_one : Low 1 := by
  have : Low (4 * 0 + 1) ↔ _ := low_step 0 1 (by omega)
  refine this.2 ⟨by omega, fun i => by simp⟩

/-- The digits seen at an odd gap: a 1, some 0s, and then the number `2t + 1`. -/
theorem low_odd (m t : Nat) : Low (2 * (2 ^ (2 * m + 1) * (2 * t + 1)) + 1) ↔ Low (2 * t + 1) := by
  have e : 2 * (2 ^ (2 * m + 1) * (2 * t + 1)) + 1 = 4 * (4 ^ m * (2 * t + 1)) + 1 := by
    have h₁ : (2 : Nat) ^ (2 * m + 1) = 2 * 4 ^ m := by
      rw [Nat.pow_succ, Nat.pow_mul]; show 4 ^ m * 2 = _; omega
    rw [h₁, Nat.mul_assoc 2]; omega
  rw [e, low_step _ 1 (by omega), low_shift]
  simp

/-- An even gap ends at a digit 2 or 3. -/
theorem low_even (m t : Nat) : ¬ Low (2 * (2 ^ (2 * m) * (2 * t + 1)) + 1) := by
  rw [Nat.pow_mul]
  show ¬ Low (2 * (4 ^ m * (2 * t + 1)) + 1)
  cases m with
  | zero =>
    rw [show 2 * (4 ^ 0 * (2 * t + 1)) + 1 = 4 * t + 3 by omega, low_step _ 3 (by omega)]
    omega
  | succ m =>
    rw [show 2 * (4 ^ (m + 1) * (2 * t + 1)) + 1 = 4 * (4 ^ m * (4 * t + 2)) + 1 by
      rw [Nat.pow_succ, show 4 * t + 2 = 2 * (2 * t + 1) by omega]
      have : 4 ^ m * 4 * (2 * t + 1) = 4 * (4 ^ m * (2 * t + 1)) := by ac_rfl
      have h' : 4 ^ m * (2 * (2 * t + 1)) = 2 * (4 ^ m * (2 * t + 1)) := by ac_rfl
      omega, low_step _ 1 (by omega), low_shift, low_step _ 2 (by omega)]
    omega

/-- The room left in the left counter after a gap. -/
theorem room (L v k a t : Nat) (h : v + 2 * (2 ^ k * (2 * t + 1)) ≤ 2 ^ L) :
    2 ^ a * (2 * (v + (2 ^ (k + 1) - 1)) + 1) + 2 * t + 2 ^ a ≤ 2 ^ (L + 1 + a) := by
  have hk := Nat.two_pow_pos k
  have ha := Nat.two_pow_pos a
  have e₁ : 2 ^ (L + 1 + a) = 2 ^ a * (2 * 2 ^ L) := by rw [Nat.pow_add, Nat.pow_succ]; ac_rfl
  have e₂ : 2 ^ k * (2 * t + 1) = 2 * (2 ^ k * t) + 2 ^ k := by rw [Nat.mul_add, Nat.mul_one]; congr 1; ac_rfl
  have e₃ : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  have hkt : t ≤ 2 ^ k * t := Nat.le_mul_of_pos_left t hk
  have h₁ : 2 * (v + (2 ^ (k + 1) - 1)) + 1 + 2 * t + 1 ≤ 2 * 2 ^ L := by rw [e₃]; omega
  have h₂ := Nat.mul_le_mul_left (2 ^ a) h₁
  have h₃ : 2 * t ≤ 2 ^ a * (2 * t) := Nat.le_mul_of_pos_left _ ha
  rw [e₁]
  simp only [Nat.mul_add, Nat.mul_one] at h₂ h₃ ⊢
  omega

/-- `eat` is the machine, for all sizes: it ends with the counters in step, or the number `2s + 1` is low. -/
theorem eat_sound : ∀ (f L v s : Nat), 0 < s → s ≤ f → v + 2 * s ≤ 2 ^ L →
    match eat f L v s with
    | none => Low (2 * s + 1)
    | some (L', v', z') => ¬ Low (2 * s + 1) ∧ v' % 2 = 0 ∧ z' % 2 = 1 ∧ v' + z' + 1 ≤ 2 ^ L' ∧
        Run 0 ⟨cons false (dl L v), app [false, false, false, false] (dr s), .C⟩ ⟨cons false (dl L' v'), dr z', .C⟩
  | 0, L, v, s, h₀, h₁, _ => by omega
  | f + 1, L, v, s, h₀, h₁, h₂ => by
    obtain ⟨t, ht⟩ := tz_spec s s h₀ (Nat.le_refl _)
    unfold eat
    generalize tz s s = k at ht
    subst ht
    have hk := Nat.two_pow_pos k
    have hdiv : 2 ^ k * (2 * t + 1) / 2 ^ (k + 1) = t := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ hk]; omega
    have hroom : v + 2 ^ (k + 1) ≤ 2 ^ L := by
      have : 2 ^ k * 1 ≤ 2 ^ k * (2 * t + 1) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.pow_succ]; omega
    simp only [hdiv]
    rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
    · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
      have hr := room L v (2 * m) (5 * m + 1) t h₂
      have hg := gap_even L v m (app [false, false, false, false] (dr t)) hroom
      rw [ite_eq_left hk2, show 2 * m / 2 = m by omega]
      have hp : 2 ≤ 2 ^ (5 * m + 1) := by have := Nat.two_pow_pos (5 * m); rw [Nat.pow_succ]; omega
      refine ⟨low_even m t, ?_, by omega, by omega, ?_⟩
      · rw [Nat.pow_succ, Nat.mul_right_comm]; omega
      · rw [dr_gap, dr_odd]; exact hg
    · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
      rw [ite_eq_right (by omega), show (2 * m + 1) / 2 = m by omega]
      have hr := room L v (2 * m + 1) (5 * m + 4) t h₂
      have hg := gap_odd L v m (app [false, false, false, false] (dr t)) hroom
      by_cases h0 : t = 0
      · rw [ite_eq_left h0]
        subst h0
        exact (low_odd m 0).2 low_one
      · rw [ite_eq_right h0]
        have hle : t ≤ f := by
          have : 1 * (2 * t + 1) ≤ 2 ^ (2 * m + 1) * (2 * t + 1) := Nat.mul_le_mul_right _ hk
          omega
        have ih := eat_sound f (L + 1 + (5 * m + 4))
          (2 ^ (5 * m + 4) * (2 * (v + (2 ^ (2 * m + 1 + 1) - 1)) + 1)) t (by omega) hle
          (by have := Nat.two_pow_pos (5 * m + 4); omega)
        revert ih
        cases eat f (L + 1 + (5 * m + 4)) (2 ^ (5 * m + 4) * (2 * (v + (2 ^ (2 * m + 1 + 1) - 1)) + 1)) t with
        | none => exact fun ih => (low_odd m t).2 ih
        | some r =>
          obtain ⟨L', v', z'⟩ := r
          rintro ⟨a, b, c, d, e⟩
          refine ⟨fun h => a ((low_odd m t).1 h), b, c, d, ?_⟩
          rw [dr_gap]
          exact (hg.trans e).le (by omega)

/-- **One rebuild.**  From the tape of `(L, Z)` the machine reaches the tape of `(L', Z') = next (L, Z)`, in
more than `Z' / 2` steps, for all sizes; and `next` has no value exactly when `Z` has only the digits 0 and 1 in base 4. -/
theorem epoch (s : Nat × Nat) (h : Good s) :
    match next s with
    | none => Low s.2
    | some s' => ¬ Low s.2 ∧ Good s' ∧ Run (s'.2 / 2 + 1) (conf s) (conf s') := by
  obtain ⟨L, Z⟩ := s
  obtain ⟨h₁, h₂, h₃⟩ := h
  simp only at h₁ h₂ h₃
  have hs := eat_sound (Z / 2) (L + 1) 0 (Z / 2) (by omega) (Nat.le_refl _) (by omega)
  have hZ : 2 * (Z / 2) + 1 = Z := by omega
  unfold next
  simp only
  revert hs
  cases eat (Z / 2) (L + 1) 0 (Z / 2) with
  | none => intro hs; rw [hZ] at hs; exact hs
  | some r =>
    obtain ⟨L', v', z'⟩ := r
    rintro ⟨a, b, c, d, e⟩
    rw [hZ] at a
    have hp : 2 ^ L' % 2 = 0 := by
      cases L' with
      | zero => omega
      | succ n => rw [Nat.pow_succ]; omega
    refine ⟨a, ⟨by simp only; omega, by simp only; omega, by simp only; rw [Nat.pow_succ]; omega⟩, ?_⟩
    have h₄ : Run 0 (conf (L, Z)) ⟨cons false (dl (L + 1) 0), app [false, false, false, false] (dr (Z / 2)), .C⟩ := by
      have : dr Z = dr (2 * (Z / 2) + 1) := by rw [hZ]
      have e₂ : dl (L + 1) 0 = cons true (cons false (dl L 0)) := dl_even L 0
      unfold conf
      simp only [this, dr_odd, e₂]
      exact run_of (n := 2) rfl
    exact ((h₄.trans e).trans (fill L' v' z' (by omega))).le (by simp only; omega)

theorem next_none_iff (s : Nat × Nat) (h : Good s) : next s = none ↔ Low s.2 := by
  have := epoch s h
  revert this
  cases next s with
  | none => exact fun h => ⟨fun _ => h, fun _ => rfl⟩
  | some s' => exact fun h => ⟨fun e => (by cases e), fun e => absurd e h.1⟩

/-! ## From blank tape -/

/-- `n` rebuilds after the first one. -/
def orbit : Nat → Option (Nat × Nat)
  | 0 => some (6, 61)
  | n + 1 => (orbit n).bind next

theorem start_run : Run 0 init (conf (6, 61)) := by
  have h : steps 165 init = some ⟨cons false (dl 6 6), dr 3, .C⟩ := by
    have h₁ := blank_reaches trans (q := .A) (n := 165) (c := (fsteps 165 (FCfg.blank .A)).get (by decide)) (by decide)
    rw [show steps 165 init = _ from h₁]
    have e : (fsteps 165 (FCfg.blank .A)).get (by decide) = ⟨[false, true, false, true, true, true, true,
        true, false, true, false, true, false, true, true], [true, false, false, false, false, true], .C⟩ := by decide
    rw [e]
    have hr : dr 3 = cons true (cons false (cons false (cons false (cons false
        (cons true (cons false (cons false (cons false (cons false blank))))))))) := by
      rw [show (3 : Nat) = 2 * (2 * 0 + 1) + 1 from rfl, dr_odd, dr_odd, dr_zero]
    rw [hr]
    simp only [cons_false_blank]
    rfl
  exact ((run_of h).trans (fill 6 6 3 (by decide))).le (Nat.zero_le _)

theorem start_good : Good (6, 61) := by refine ⟨?_, ?_, ?_⟩ <;> decide

theorem orbit_good : ∀ (n : Nat) (s : Nat × Nat), orbit n = some s → Good s ∧ Run n init (conf s)
  | 0, s, h => by
    cases h; exact ⟨start_good, start_run⟩
  | n + 1, s, h => by
    unfold orbit at h
    cases h₁ : orbit n with
    | none => rw [h₁] at h; cases h
    | some p =>
      rw [h₁] at h
      have h₂ : next p = some s := h
      obtain ⟨g, r⟩ := orbit_good n p h₁
      have e := epoch p g
      rw [h₂] at e
      exact ⟨e.2.1, (r.trans e.2.2).le (by omega)⟩

/-- **What a halt needs.**  If the machine halts from blank tape, some number of the orbit has only the digits 0 and 1
in base 4 (and there the map ends). -/
theorem halts_needs_low (h : HaltsFromBlank) : ∃ n s, orbit n = some s ∧ Low s.2 := by
  apply Classical.byContradiction
  intro hn
  have all : ∀ n, ∃ s, orbit n = some s := by
    intro n
    induction n with
    | zero => exact ⟨_, rfl⟩
    | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      cases e : next s with
      | none => exact absurd ⟨n, s, hs, (next_none_iff s (orbit_good n s hs).1).1 e⟩ hn
      | some s' => exact ⟨s', by unfold orbit; rw [hs]; exact e⟩
  refine not_halts_of_forall trans (fun n => ?_) h
  obtain ⟨s, hs⟩ := all n
  obtain ⟨m, hm, r⟩ := (orbit_good n s hs).2
  rw [show m = n + (m - n) by omega] at r
  exact steps_le trans r

/-- `n` rebuilds from `s`, for evaluation. -/
def rebuilds : Nat → Nat × Nat → Option (Nat × Nat)
  | 0, s => some s
  | n + 1, s =>
    match next s with
    | none => none
    | some s' => rebuilds n s'

theorem rebuilds_run : ∀ (n : Nat) (s s' : Nat × Nat), Good s → rebuilds (n + 1) s = some s' →
    Run (s'.2 / 2) (conf s) (conf s')
  | n, s, s', g, h => by
    unfold rebuilds at h
    have e := epoch s g
    cases h₁ : next s with
    | none => rw [h₁] at h; cases h
    | some p =>
      rw [h₁] at h e
      cases n with
      | zero => cases h; exact e.2.2.le (by omega)
      | succ n => exact (e.2.2.trans (rebuilds_run n p s' e.2.1 h)).le (by omega)

/-- `n + 1` rebuilds end at a number of at least `2^(N+1)`: no halt in the first `2^N` steps. -/
def farOK (n N : Nat) : Bool :=
  match rebuilds (n + 1) (6, 61) with
  | none => false
  | some (_, Z) => decide (2 ^ (N + 1) ≤ Z)

theorem far_run {n N : Nat} (h : farOK n N = true) : ∃ c, steps (2 ^ N) init = some c := by
  unfold farOK at h
  cases e : rebuilds (n + 1) (6, 61) with
  | none => rw [e] at h; cases h
  | some p =>
    obtain ⟨L, Z⟩ := p
    rw [e] at h
    have hZ : 2 ^ (N + 1) ≤ Z := of_decide_eq_true h
    obtain ⟨m, hm, r⟩ := (start_run.trans (rebuilds_run n _ _ start_good e))
    simp only at hm
    rw [Nat.pow_succ] at hZ
    rw [show m = 2 ^ N + (m - 2 ^ N) by omega] at r
    exact steps_le trans r

/-- 1,000 rebuilds, checked by Lean's kernel alone: no halt in the first `2^8000` steps. -/
theorem far_kernel : ∃ c, steps (2 ^ 8000) init = some c := far_run (n := 999) (by decide +kernel)

end H95121
