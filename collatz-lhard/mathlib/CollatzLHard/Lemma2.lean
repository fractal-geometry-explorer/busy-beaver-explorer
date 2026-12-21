import CollatzLHard.Basic
import Mathlib

/-!
# Lemma 2: exact operations on two records, with the cost bound

A pair of records `X`, `Y = 3^d X + c` (relation (5)).  One step prescribes the parity `x ∈ {0,1}` of the lower record
`X`; the parity of `Y` is then that of `x + c`, and the pair parameters move by `mstep` (the same update as the core
`Finite.pstep`).  At `d = 0` the two records may be relabelled, which replaces `c` by `−c` and costs nothing.

`Reach k s p q`: from parameters `p` one reaches parameters `q` in exactly `k` steps, with `s` recording whether the
two records have exchanged roles (an odd number of relabellings).

* `reach_sound`: this is what really happens to the integer records, given that the lower record's parities follow
  a fixed sequence (one prescribed bit per step).
* `lemma2_equal`: from `(d, c) ≠ (0, 0)` one reaches `(0, 1)` (equal exponents, records differing by one) in at most
  `200 (1 + d + log₂(2 + |c|))²` steps.
* `lemma2_launch`, `lemma2`: from there, exponent gap `R` in at most `2R` more steps, with either record on top.
-/

namespace Collatz.L2
open Collatz

/-- One step of the pair parameters when the lower record has parity `x` (`none` if the gap would go negative). -/
def mstep (d : ℕ) (c : ℤ) (x : ℕ) : Option (ℕ × ℤ) :=
  let y : ℕ := if ((x : ℤ) + c) % 2 = 0 then 0 else 1
  if x ≤ d + y then
    let d' := d + y - x
    some (d', (3 ^ y * c + y - 3 ^ d' * x) / 2)
  else none

theorem par_iff (X c : ℤ) (x : ℕ) (hx : x ≤ 1) :
    par X = x ↔ par (X + c) = (if ((x : ℤ) + c) % 2 = 0 then 0 else 1) := by
  unfold par
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with rfl | rfl <;>
    by_cases h1 : X % 2 = 0 <;> by_cases h2 : (X + c) % 2 = 0 <;> by_cases h3 : ((0 : ℕ) + c : ℤ) % 2 = 0 <;>
    by_cases h4 : ((1 : ℕ) + c : ℤ) % 2 = 0 <;> simp_all <;> omega

/-- `mstep` is what really happens to the records. -/
theorem mstep_sound (X c : ℤ) (d d' : ℕ) (c' : ℤ) (hs : mstep d c (par X) = some (d', c')) :
    T (3 ^ d * X + c) = 3 ^ d' * T X + c' := by
  unfold mstep at hs
  have hy : par (3 ^ d * X + c) = (if ((par X : ℕ) + c : ℤ) % 2 = 0 then 0 else 1) := by
    rw [par_pow_mul_add]; unfold par
    by_cases h1 : X % 2 = 0 <;> by_cases h2 : (X + c) % 2 = 0 <;> simp [h1, h2] <;> omega
  generalize hyv : (if ((par X : ℕ) + c : ℤ) % 2 = 0 then 0 else 1 : ℕ) = y at hs hy
  dsimp only at hs
  split at hs
  · rename_i hle
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    have := pair_step X c d (d + y - par X) (par X) y rfl hy (by omega)
    omega
  · simp at hs

/-- Reachability in exactly `k` steps; `s` flips at each relabelling. -/
inductive Reach : ℕ → Bool → ℕ × ℤ → ℕ × ℤ → Prop
  | refl (p : ℕ × ℤ) : Reach 0 false p p
  | step {d : ℕ} {c : ℤ} {x : ℕ} {p q : ℕ × ℤ} {k : ℕ} {s : Bool} (hx : x ≤ 1) (h : mstep d c x = some p) :
      Reach k s p q → Reach (k + 1) s (d, c) q
  | swap {c : ℤ} {k : ℕ} {s : Bool} {q : ℕ × ℤ} : Reach k s (0, -c) q → Reach k (!s) (0, c) q

theorem Reach.trans {k l : ℕ} {s t : Bool} {p q r : ℕ × ℤ} (h1 : Reach k s p q) (h2 : Reach l t q r) :
    Reach (k + l) (s ^^ t) p r := by
  induction h1 with
  | refl p => simpa using h2
  | step hx h _ ih => rw [Nat.add_right_comm]; exact Reach.step hx h (ih h2)
  | @swap c k s' q' _ ih =>
    have := Reach.swap (ih h2)
    rwa [show (!(s' ^^ t)) = ((!s') ^^ t) by cases s' <;> cases t <;> rfl] at this

/-- **Soundness.**  Along a reachable path the parities of both records are fixed sequences (prescribing either one
forces the other), and after `k` steps the records satisfy the final relation, in the orientation recorded by `s`. -/
theorem reach_sound {k : ℕ} {s : Bool} {p q : ℕ × ℤ} (h : Reach k s p q) :
    ∃ px py : ℕ → ℕ, ∀ X Y : ℤ, Y = 3 ^ p.1 * X + p.2 →
      ((∀ i < k, par (Tn i X) = px i) ∨ (∀ i < k, par (Tn i Y) = py i)) →
      (∀ i < k, par (Tn i X) = px i) ∧ (∀ i < k, par (Tn i Y) = py i) ∧
      (if s then Tn k X = 3 ^ q.1 * Tn k Y + q.2 else Tn k Y = 3 ^ q.1 * Tn k X + q.2) := by
  induction h with
  | refl p =>
    refine ⟨fun _ => 0, fun _ => 0, fun X Y hY _ => ⟨by simp, by simp, ?_⟩⟩
    simp [Tn, hY]
  | @step d c x p q k s hx hm _ ih =>
    obtain ⟨px, py, ih⟩ := ih
    obtain ⟨d', c'⟩ := p
    let y : ℕ := if ((x : ℤ) + c) % 2 = 0 then 0 else 1
    refine ⟨fun i => if i = 0 then x else px (i - 1), fun i => if i = 0 then y else py (i - 1), ?_⟩
    intro X Y hY hor
    simp only at hY
    have key : par X = x ↔ par Y = y := by rw [hY, par_pow_mul_add]; exact par_iff X c x hx
    have hx0 : par X = x := by
      rcases hor with h | h
      · simpa [Tn] using h 0 (by omega)
      · exact key.mpr (by simpa [Tn] using h 0 (by omega))
    have hT : T Y = 3 ^ d' * T X + c' := by rw [hY]; exact mstep_sound X c d d' c' (by rw [hx0]; exact hm)
    have hor' : (∀ i < k, par (Tn i (T X)) = px i) ∨ (∀ i < k, par (Tn i (T Y)) = py i) := by
      rcases hor with h | h
      · left; intro i hi; simpa [Tn] using h (i + 1) (by omega)
      · right; intro i hi; simpa [Tn] using h (i + 1) (by omega)
    obtain ⟨h1, h2, h3⟩ := ih (T X) (T Y) hT hor'
    refine ⟨?_, ?_, by simpa [Tn] using h3⟩
    · intro i hi
      rcases i with _ | i
      · simpa [Tn] using hx0
      · simpa [Tn] using h1 i (by omega)
    · intro i hi
      rcases i with _ | i
      · simpa [Tn] using key.mp hx0
      · simpa [Tn] using h2 i (by omega)
  | @swap c k s q _ ih =>
    obtain ⟨px, py, ih⟩ := ih
    refine ⟨py, px, fun X Y hY hor => ?_⟩
    simp only [pow_zero, one_mul] at hY
    obtain ⟨h1, h2, h3⟩ := ih Y X (by simp [hY]) hor.symm
    refine ⟨h2, h1, ?_⟩
    cases s <;> simpa using h3

/-- Soundness in the form used: prescribing one bit per step (the lower record's parity). -/
theorem reach_sound' {k : ℕ} {s : Bool} {d d' : ℕ} {c c' : ℤ} (h : Reach k s (d, c) (d', c')) :
    ∃ px : ℕ → ℕ, ∀ X : ℤ, (∀ i < k, par (Tn i X) = px i) →
      if s then Tn k X = 3 ^ d' * Tn k (3 ^ d * X + c) + c' else Tn k (3 ^ d * X + c) = 3 ^ d' * Tn k X + c' := by
  obtain ⟨px, py, H⟩ := reach_sound h
  exact ⟨px, fun X hX => (H X _ rfl (Or.inl hX)).2.2⟩

/-! ## The moves -/

theorem halve_step (d : ℕ) (c : ℤ) (hc : c % 2 = 0) : mstep d c 0 = some (d, c / 2) := by
  simp [mstep, hc]

theorem unmerge_step (d : ℕ) : mstep d 0 1 = some (d, (1 - 3 ^ d) / 2) := by
  simp [mstep]

theorem descend_step (d : ℕ) (c : ℤ) (hc : c % 2 = 1) : mstep (d + 1) c 1 = some (d, (c - 3 ^ d) / 2) := by
  have : (1 + c) % 2 = 0 := by omega
  simp [mstep, this]

theorem cross_step (c : ℤ) (hc : c % 2 = 1) : mstep 0 (-c) 0 = some (1, (1 - 3 * c) / 2) := by
  simp [mstep, hc]
  ring_nf

/-- The special path avoiding the merge at `(1, 1)`. -/
theorem special_path : Reach 4 false (1, 1) (0, -1) := by
  refine Reach.step (x := 0) (p := (2, 2)) (by omega) (by simp [mstep]) ?_
  refine Reach.step (x := 0) (p := (2, 1)) (by omega) (by simp [mstep]) ?_
  refine Reach.step (x := 1) (p := (1, -1)) (by omega) (by simp [mstep]) ?_
  refine Reach.step (x := 1) (p := (0, -1)) (by omega) (by simp [mstep]) ?_
  exact Reach.refl _

/-- Strip all factors of two from `c ≠ 0` by even steps. -/
theorem halve_all (d : ℕ) : ∀ (m : ℕ) (c : ℤ), c ≠ 0 → |c| < 2 ^ m →
    ∃ j ≤ m, ∃ c' : ℤ, c' % 2 = 1 ∧ c = 2 ^ j * c' ∧ Reach j false (d, c) (d, c') := by
  intro m
  induction m with
  | zero => intro c hc h; simp at h; exact absurd h hc
  | succ m ih =>
    intro c hc h
    by_cases ho : c % 2 = 1
    · exact ⟨0, by omega, c, ho, by simp, Reach.refl _⟩
    · have he : c % 2 = 0 := by omega
      have h2 : |c / 2| < 2 ^ m := by
        have := abs_lt.mp h
        rw [pow_succ] at this
        apply abs_lt.mpr
        generalize (2 : ℤ) ^ m = B at *
        omega
      obtain ⟨j, hj, c', ho', hc', hr⟩ := ih (c / 2) (by omega) h2
      refine ⟨j + 1, by omega, c', ho', ?_, Reach.step (x := 0) (by omega) (halve_step d c he) hr⟩
      rw [pow_succ, mul_comm (2 ^ j : ℤ) 2, mul_assoc, ← hc']
      omega

theorem abs_le_of_eq_pow_mul {c c' : ℤ} {j : ℕ} (h : c = 2 ^ j * c') : |c'| ≤ |c| := by
  rw [h, abs_mul]
  have : (1 : ℤ) ≤ |2 ^ j| := by rw [abs_pow]; exact one_le_pow₀ (by norm_num)
  nlinarith [abs_nonneg c']

/-! ## Phase A: lower the gap to zero -/

theorem phaseA (m : ℕ) : ∀ (d : ℕ) (c : ℤ), (d, c) ≠ (0, 0) → |c| < 2 ^ m → (3 : ℤ) ^ d < 2 ^ m →
    ∃ k ≤ d * (m + 2) + 4, ∃ s, ∃ c' : ℤ, c' ≠ 0 ∧ |c'| < 2 ^ m ∧ Reach k s (d, c) (0, c') := by
  intro d
  induction d with
  | zero =>
    intro c hc h _
    exact ⟨0, by omega, false, c, by simpa using hc, h, Reach.refl _⟩
  | succ d ih =>
    intro c _ hc h3
    have h3' : (3 : ℤ) ^ (d + 1) = 3 * 3 ^ d := by ring
    have hpos : (1 : ℤ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
    -- step 1: make `c` nonzero
    obtain ⟨u, hu, c1, hc1, hb1, hr1⟩ : ∃ u ≤ 1, ∃ c1 : ℤ, c1 ≠ 0 ∧ |c1| < 2 ^ m ∧
        Reach u false (d + 1, c) (d + 1, c1) := by
      by_cases h0 : c = 0
      · subst h0
        refine ⟨1, le_rfl, (1 - 3 ^ (d + 1)) / 2, ?_, ?_,
          Reach.step (x := 1) le_rfl (unmerge_step (d + 1)) (Reach.refl _)⟩
        · rw [h3']; omega
        · apply abs_lt.mpr; rw [h3'] at h3 ⊢; generalize (2 : ℤ) ^ m = B at *; constructor <;> omega
      · exact ⟨0, by omega, c, h0, hc, Reach.refl _⟩
    -- step 2: make it odd
    obtain ⟨j, hj, c2, ho2, he2, hr2⟩ := halve_all (d + 1) m c1 hc1 hb1
    have hb2 : |c2| < 2 ^ m := lt_of_le_of_lt (abs_le_of_eq_pow_mul he2) hb1
    by_cases hsp : d = 0 ∧ c2 = 1
    · obtain ⟨rfl, rfl⟩ := hsp
      refine ⟨u + (j + 4), by nlinarith, false, -1, by norm_num, ?_, ?_⟩
      · simp at h3 ⊢; linarith
      · simpa using hr1.trans (hr2.trans special_path)
    · -- step 3: descend
      have hr3 := Reach.step (x := 1) (k := 0) (s := false) le_rfl (descend_step d c2 ho2) (Reach.refl _)
      set c3 := (c2 - 3 ^ d) / 2 with hc3
      have hb3 : |c3| < 2 ^ m := by
        have := abs_lt.mp hb2
        apply abs_lt.mpr
        rw [h3'] at h3
        generalize (2 : ℤ) ^ m = B at *
        generalize (3 : ℤ) ^ d = P at *
        constructor <;> omega
      have hne : (d, c3) ≠ (0, 0) := by
        intro h0
        simp only [Prod.mk.injEq] at h0
        obtain ⟨rfl, h0⟩ := h0
        apply hsp; refine ⟨rfl, ?_⟩
        simp at hc3; omega
      have h3d : (3 : ℤ) ^ d < 2 ^ m := by linarith
      obtain ⟨k', hk', s', c', hc', hb', hr'⟩ := ih c3 hne hb3 h3d
      refine ⟨u + (j + (1 + k')), ?_, s', c', hc', hb', ?_⟩
      · nlinarith
      · simpa using hr1.trans (hr2.trans (hr3.trans hr'))

/-! ## Phase B: at equal exponents, shrink the displacement to one -/

theorem phaseB (n : ℕ) : ∀ c : ℤ, c ≠ 0 → 7 ^ n * |c| < 8 ^ n →
    ∃ k ≤ n * (n + 4), ∃ s, Reach k s (0, c) (0, 1) := by
  induction n with
  | zero =>
    intro c hc h
    simp at h
    exact absurd h hc
  | succ n ih =>
    have hP : (0 : ℤ) < 7 ^ n := by positivity
    have hQ : (0 : ℤ) < 8 ^ n := by positivity
    have key : ∀ c : ℤ, 0 < c → 7 ^ (n + 1) * c < 8 ^ (n + 1) →
        ∃ k ≤ (n + 1) * (n + 1 + 4), ∃ s, Reach k s (0, c) (0, 1) := by
      intro c hc h
      rw [pow_succ, pow_succ] at h
      by_cases h1 : c = 1
      · exact ⟨0, by omega, false, by subst h1; exact Reach.refl _⟩
      by_cases hev : c % 2 = 0
      · -- halve
        obtain ⟨h', rfl⟩ : ∃ h', c = 2 * h' := ⟨c / 2, by omega⟩
        have hh : 0 < h' := by omega
        have hb : 7 ^ n * |h'| < 8 ^ n := by
          rw [abs_of_pos hh]; nlinarith [mul_pos hP hh]
        obtain ⟨k, hk, s, hr⟩ := ih h' (by omega) hb
        refine ⟨k + 1, by nlinarith, s, Reach.step (x := 0) (by omega) (halve_step 0 _ hev) ?_⟩
        simpa using hr
      · -- odd `c ≥ 3`: cross to gap one, strip twos, descend
        have ho : c % 2 = 1 := by omega
        have hc3 : 3 ≤ c := by omega
        have hlt : c < 2 ^ (n + 1) := by
          have h8 : (8 : ℤ) ^ (n + 1) ≤ 7 ^ (n + 1) * 2 ^ (n + 1) := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
          have : 7 ^ (n + 1) * c < 7 ^ (n + 1) * 2 ^ (n + 1) := by
            have h' : 7 ^ (n + 1) * c < 8 ^ (n + 1) := by rw [pow_succ, pow_succ]; linarith
            linarith
          exact lt_of_mul_lt_mul_left this (by positivity)
        have hr1 : Reach 1 true (0, c) (1, (1 - 3 * c) / 2) := by
          have := Reach.swap (c := c) (Reach.step (x := 0) (k := 0) (s := false) (by omega) (cross_step c ho)
            (Reach.refl _))
          simpa using this
        set e := (1 - 3 * c) / 2 with he
        have heb : |e| < 2 ^ (n + 2) := by
          apply abs_lt.mpr
          rw [show n + 2 = n + 1 + 1 by omega, pow_succ]
          generalize (2 : ℤ) ^ (n + 1) = B at *
          constructor <;> omega
        obtain ⟨j, hj, e2, ho2, he2, hr2⟩ := halve_all 1 (n + 2) e (by omega) heb
        have hneg : e2 < 0 := by
          by_contra hn; push Not at hn
          have : 0 ≤ (2 : ℤ) ^ j * e2 := by positivity
          omega
        have hge : e ≤ e2 := by
          have : (1 : ℤ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
          rw [he2]; nlinarith
        have hr3 := Reach.step (x := 1) (k := 0) (s := false) le_rfl (descend_step 0 e2 ho2) (Reach.refl _)
        simp only [pow_zero] at hr3
        set c3 := (e2 - 1) / 2 with hc3
        have hc3n : c3 < 0 := by omega
        have h8 : 8 * (-c3) ≤ 7 * c := by omega
        have hb : 7 ^ n * |c3| < 8 ^ n := by
          rw [abs_of_neg hc3n]
          have : 7 ^ n * (8 * (-c3)) ≤ 7 ^ n * (7 * c) := mul_le_mul_of_nonneg_left h8 hP.le
          nlinarith
        obtain ⟨k', hk', s', hr'⟩ := ih c3 (by omega) hb
        refine ⟨1 + (j + (1 + k')), by nlinarith, _, hr1.trans (hr2.trans (hr3.trans hr'))⟩
    intro c hc h
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · rw [abs_of_neg hneg] at h
      obtain ⟨k, hk, s, hr⟩ := key (-c) (by omega) h
      exact ⟨k, hk, !s, Reach.swap (by simpa using hr)⟩
    · rw [abs_of_pos hpos] at h
      exact key c hpos h

/-! ## Lemma 2 -/

/-- **Lemma 2, first part.**  From `(d, c) ≠ (0, 0)` (two distinct records) one reaches equal exponents with records
differing by one in `O((1 + d + log(2 + |c|))²)` steps. -/
theorem lemma2_equal (d : ℕ) (c : ℤ) (h : (d, c) ≠ (0, 0)) :
    ∃ k ≤ 200 * (1 + d + Nat.log 2 (2 + c.natAbs)) ^ 2, ∃ s, Reach k s (d, c) (0, 1) := by
  set S := 1 + d + Nat.log 2 (2 + c.natAbs) with hS
  have hbc : |c| < 2 ^ (2 * S) := by
    have h1 : 2 + c.natAbs < 2 ^ (Nat.log 2 (2 + c.natAbs) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : 2 ^ (Nat.log 2 (2 + c.natAbs) + 1) ≤ 2 ^ (2 * S) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Int.abs_eq_natAbs]
    have : c.natAbs < 2 ^ (2 * S) := by omega
    exact_mod_cast this
  have h3 : (3 : ℤ) ^ d < 2 ^ (2 * S) := by
    rw [pow_mul]; norm_num
    calc (3 : ℤ) ^ d ≤ 4 ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ < 4 ^ S := pow_lt_pow_right₀ (by norm_num) (by omega)
  obtain ⟨k1, hk1, s1, c', hc', hb', hr1⟩ := phaseA (2 * S) d c h hbc h3
  have hB : 7 ^ (6 * (2 * S)) * |c'| < 8 ^ (6 * (2 * S)) := by
    have hp : (0 : ℤ) < 7 ^ (6 * (2 * S)) := by positivity
    calc 7 ^ (6 * (2 * S)) * |c'| < 7 ^ (6 * (2 * S)) * 2 ^ (2 * S) := mul_lt_mul_of_pos_left hb' hp
      _ = ((7 : ℤ) ^ 6 * 2) ^ (2 * S) := by rw [mul_pow, pow_mul]
      _ ≤ ((8 : ℤ) ^ 6) ^ (2 * S) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = 8 ^ (6 * (2 * S)) := (pow_mul 8 6 (2 * S)).symm
  obtain ⟨k2, hk2, s2, hr2⟩ := phaseB (6 * (2 * S)) c' hc' hB
  refine ⟨k1 + k2, ?_, _, hr1.trans hr2⟩
  have hd : d + 1 ≤ S := by omega
  nlinarith

/-- Launch upward: `(d, 1)` to `(d + R, 1)` in `2R` steps. -/
theorem launch_up (d R : ℕ) : Reach (2 * R) false (d, 1) (d + R, 1) := by
  induction R with
  | zero => exact Reach.refl _
  | succ R ih =>
    have h1 : mstep (d + R) 1 0 = some (d + R + 1, 2) := by simp [mstep]
    have h2 : mstep (d + R + 1) 2 0 = some (d + R + 1, 1) := by simp [mstep]
    have := ih.trans (Reach.step (x := 0) (by omega) h1 (Reach.step (x := 0) (by omega) h2 (Reach.refl _)))
    simpa [show 2 * R + (0 + 1 + 1) = 2 * (R + 1) by omega, show d + R + 1 = d + (R + 1) by omega] using this

/-- Launch downward: `(d, −1)` to `(d + R, −1)` in `R` steps. -/
theorem launch_down (d R : ℕ) : Reach R false (d, -1) (d + R, -1) := by
  induction R with
  | zero => exact Reach.refl _
  | succ R ih =>
    have h1 : mstep (d + R) (-1) 0 = some (d + R + 1, -1) := by simp [mstep]
    have := ih.trans (Reach.step (x := 0) (by omega) h1 (Reach.refl _))
    simpa [show d + R + 1 = d + (R + 1) by omega] using this

/-- **Lemma 2, second part.**  From `(0, 1)`, gap `R` in at most `2R` steps, with either orientation. -/
theorem lemma2_launch (R : ℕ) (b : Bool) : ∃ k ≤ 2 * R, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ Reach k b (0, 1) (R, e) := by
  cases b
  · exact ⟨2 * R, le_rfl, 1, Or.inl rfl, by simpa using launch_up 0 R⟩
  · refine ⟨R, by omega, -1, Or.inr rfl, ?_⟩
    have := Reach.swap (c := 1) (launch_down 0 R)
    simpa using this

/-- **Lemma 2.**  Two distinct records at parameters `(d, c)` can be brought to exponent gap `R`, records related by
`± 1`, with either record on top (`b`), in at most `200 (1 + d + log₂(2 + |c|))² + 2R` steps; by `reach_sound'` the
records really do this when the lower record's parities follow a prescribed sequence. -/
theorem lemma2 (d : ℕ) (c : ℤ) (h : (d, c) ≠ (0, 0)) (R : ℕ) (b : Bool) :
    ∃ k ≤ 200 * (1 + d + Nat.log 2 (2 + c.natAbs)) ^ 2 + 2 * R, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      Reach k b (d, c) (R, e) := by
  obtain ⟨k1, hk1, s, hr1⟩ := lemma2_equal d c h
  obtain ⟨k2, hk2, e, he, hr2⟩ := lemma2_launch R (s ^^ b)
  refine ⟨k1 + k2, by omega, e, he, ?_⟩
  have := hr1.trans hr2
  rwa [show (s ^^ (s ^^ b)) = b by cases s <;> cases b <;> rfl] at this

end Collatz.L2
