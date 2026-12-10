import NormMap

/-!
# Arrivals are a row apart (1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC)

After the collision the tail behind the end counter is one base-3 number v (`NormMap.lean`): a carry adds 2, and
one clean-up step (one or two trips, `NormLink.lean`) turns v = 3^j·u (u not divisible by 3) into 3^(j+1)·g u.
The *front* is j, the lowest nonzero digit; only the front moves. A walking defect arrives at the far end when the
front reaches the top of the row (the defect `2 0` in the row's last two words); right after an arrival every digit
of v is 0 again, because everything below the front was 0.

* **`step_bound`**: v < 2·3^L implies 3^(j+1)·g u < 2·3^(L+1): one step raises the bound by one level.
* **`burst_bound`**: a burst of c ≤ 3^L carries also raises it by at most one level.
* **`run_bound`**, **`front_le`**: from v = 0, after t steps and b bursts of at most 3^L0 carries each, v < 2·3^(L0+t+b),
  so the front is at most L0 + t + b.

So the next arrival after one at a row of m words needs t + b ≥ m - 2 - L0 clean-up steps and bursts, hence at
least m - 2 - L0 - b trips. With m in the billions of words and L0, b tiny (log3 of an epoch's carries, a few
bursts), consecutive arrivals are far more than 27 trips apart, so the trap of `UpCounter.lean` (`tarr<i>`: a
second arrival within about 3^j ≤ 27 trips of one that left a `0000` top word) is never sprung while the far
block has at most 4 digits.

Kernel only.
-/

namespace NormMap

/-- **One clean-up step** keeps the bound v < 2·3^L, one level up. -/
theorem step_bound (L j u : Nat) (hu : u % 3 ≠ 0) (h : 3 ^ j * u < 2 * 3 ^ L) :
    3 ^ (j + 1) * g u < 2 * 3 ^ (L + 1) := by
  have hp : 3 ^ (j + 1) = 3 * 3 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  have hq : 3 ^ (L + 1) = 3 * 3 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hp, hq]
  have hpos : 0 < 3 ^ j := Nat.pow_pos (show 0 < 3 by decide)
  unfold g
  split
  · rename_i h2
    rcases (by omega : u = 2 ∨ 5 ≤ u) with rfl | h5
    · -- u = 2: then j < L
      have hjL : j < L := by
        rcases Nat.lt_or_ge j L with hl | hl
        · exact hl
        · exfalso
          have : 3 ^ L ≤ 3 ^ j := Nat.pow_le_pow_right (by decide) hl
          omega
      have : 3 ^ (j + 1) ≤ 3 ^ L := Nat.pow_le_pow_right (by decide) hjL
      rw [hp] at this
      have e : 2 / 3 + 4 = 4 := by decide
      rw [e]
      omega
    · -- u ≥ 5: 3·(u/3 + 4) = u + 10 ≤ 3u, so the step at most triples v
      have h3 : 3 * (u / 3 + 4) ≤ 3 * u := by omega
      have h4 : 3 * 3 ^ j * (u / 3 + 4) ≤ 3 * (3 ^ j * u) := by
        rw [Nat.mul_comm 3 (3 ^ j), Nat.mul_assoc, Nat.mul_left_comm 3 (3 ^ j) u]
        exact Nat.mul_le_mul_left _ h3
      omega
  · have h3 : 3 * (u / 3) ≤ u := Nat.mul_div_le u 3
    have h4 : 3 * 3 ^ j * (u / 3) ≤ 3 ^ j * u := by
      rw [Nat.mul_comm 3 (3 ^ j), Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h3
    omega

/-- **A burst** of c ≤ 3^L carries (v gains 2c) also moves the bound up by at most one level. -/
theorem burst_bound (L v c : Nat) (h : v < 2 * 3 ^ L) (hc : c ≤ 3 ^ L) : v + 2 * c < 2 * 3 ^ (L + 1) := by
  rw [Nat.pow_succ]; omega

/-- The tail number from a clean tail: `t` clean-up steps and `b` bursts of at most `C` carries each. -/
inductive Run (C : Nat) : Nat → Nat → Nat → Prop
  | clean : Run C 0 0 0
  | step {t b j u : Nat} : Run C t b (3 ^ j * u) → u % 3 ≠ 0 → Run C (t + 1) b (3 ^ (j + 1) * g u)
  | burst {t b v c : Nat} : Run C t b v → c ≤ C → Run C t (b + 1) (v + 2 * c)

theorem pow_mono {a b : Nat} (h : a ≤ b) : 3 ^ a ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) h

/-- **The bound along a run**: with C ≤ 3^L0, v < 2·3^(L0 + t + b). -/
theorem run_bound (C L0 : Nat) (hC : C ≤ 3 ^ L0) : ∀ {t b v : Nat}, Run C t b v → v < 2 * 3 ^ (L0 + t + b)
  | _, _, _, .clean => by have := Nat.pow_pos (n := L0 + 0 + 0) (show 0 < 3 by decide); omega
  | _, _, _, .step (t := t) (b := b) (j := j) (u := u) h hu => by
    have := step_bound (L0 + t + b) j u hu (run_bound C L0 hC h)
    rwa [show L0 + (t + 1) + b = L0 + t + b + 1 by omega]
  | _, _, _, .burst (t := t) (b := b) (v := v) (c := c) h hc => by
    have hc' : c ≤ 3 ^ (L0 + t + b) := Nat.le_trans hc (Nat.le_trans hC (pow_mono (show L0 ≤ L0 + t + b by omega)))
    have := burst_bound (L0 + t + b) v c (run_bound C L0 hC h) hc'
    rwa [show L0 + t + (b + 1) = L0 + t + b + 1 by omega]

/-- **The front moves at most one digit per step or burst**: if v = 3^j·u with u ≥ 1 then j ≤ L0 + t + b. -/
theorem front_le (C L0 : Nat) (hC : C ≤ 3 ^ L0) {t b j u : Nat} (h : Run C t b (3 ^ j * u)) (hu : 1 ≤ u) :
    j ≤ L0 + t + b := by
  have hb := run_bound C L0 hC h
  rcases Nat.lt_or_ge (L0 + t + b) j with hl | hl
  · exfalso
    have h1 : 3 ^ (L0 + t + b + 1) ≤ 3 ^ j := pow_mono hl
    rw [Nat.pow_succ] at h1
    have : 3 ^ j ≤ 3 ^ j * u := Nat.le_mul_of_pos_right _ hu
    omega
  · exact hl

/-- **Arrivals are a row apart**: for the front to reach digit `m - 2` (a defect `2 0` in the last two words of a
row of m words) from a clean tail, the steps and bursts together number at least m - 2 - L0. -/
theorem arrival_gap (C L0 m : Nat) (hC : C ≤ 3 ^ L0) {t b u : Nat} (h : Run C t b (3 ^ (m - 2) * u)) (hu : 1 ≤ u) :
    m - 2 ≤ L0 + t + b :=
  front_le C L0 hC h hu

/-- The walking defect itself: 5 = digits 2, 1 is a fixed point of g, so it moves exactly one digit per step. -/
example (j : Nat) : 3 ^ (j + 1) * g 5 = 3 ^ (j + 1) * 5 := by rw [g_five]

end NormMap
